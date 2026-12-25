import GuardedCompactOrder

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedDualPrograms ATG.PaperIIICatalan
open Set
noncomputable section

def usedConj (p q : Nat) (L : List SideProbe) : FullFormula :=
  conjunction (L.map (sideGrant p q))
def usedDNF (p q : Nat) (rows : List (List SideProbe)) : FullFormula :=
  disjunction (rows.map (usedConj p q))
def conjRegion (L : List SideProbe) : Set ResourcePoint :=
  {u | ∀ a∈L,u∈probeRegion a}

theorem conjRegion_open (L : List SideProbe) : IsOpen (conjRegion L) := by
  induction L with
  | nil =>
    have he : conjRegion []=univ := by ext u; simp [conjRegion]
    rw [he]; exact isOpen_univ
  | cons a L ih =>
    have he : conjRegion (a::L)=probeRegion a ∩ conjRegion L := by
      ext u
      simp [conjRegion]
    rw [he]
    exact (probeRegion_open a).inter ih

theorem usedConj_stable (p q : Nat) (L : List SideProbe) : ShiftStable (usedConj p q L) := by
  apply conjunction_stable
  intro z hz
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
  exact (closed_iff_shiftStable _).mp (sideGrant_closed p q a)

theorem usedDNF_stable (p q : Nat) (rows : List (List SideProbe)) : ShiftStable (usedDNF p q rows) := by
  apply disjunction_stable
  intro z hz
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
  exact usedConj_stable p q a

theorem closedMixed_split_ax (p q : Nat) (u : ResourcePoint) (z : FullFormula)
    (hz : closedTwoPrime p q u.1 u.2 0 z) :
    closedSeed V0.Axiom z ∨ ∃ a : SideProbe, u∈probeRegion a ∧ sideGrant p q a=z := by
  obtain ⟨w,hw,rfl⟩:=hz
  rcases hw with h|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩
  · exact Or.inl ⟨w,h,rfl⟩
  · exact Or.inr ⟨(false,⟨k,a,d,ha,had⟩),hr,rfl⟩
  · exact Or.inr ⟨(true,⟨k,a,d,ha,had⟩),hr,rfl⟩
  · exact ((not_lt_of_ge (rate_pos ha hd).le) hr).elim

theorem finite_probe_support (p q : Nat) (u : ResourcePoint) (L : List FullFormula)
    (hL : ∀ z∈L,closedTwoPrime p q u.1 u.2 0 z) :
    ∃ P : List SideProbe, u∈conjRegion P ∧
      ∀ z∈L,closedSeed V0.Axiom z ∨ ∃ a∈P,sideGrant p q a=z := by
  induction L with
  | nil=>exact ⟨[],by simp [conjRegion],by simp⟩
  | cons z L ih=>
    obtain ⟨P,hP,hrest⟩:=ih (fun w hw=>hL w (by simp [hw]))
    rcases closedMixed_split_ax p q u z (hL z (by simp)) with hz|⟨a,ha,he⟩
    · refine ⟨P,hP,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact Or.inl hz
      · exact hrest w hw
    · refine ⟨a::P,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ha
        · exact hP b hb
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact Or.inr ⟨a,by simp,he⟩
        · rcases hrest w hw with hb|⟨b,hb,hbe⟩
          · exact Or.inl hb
          · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,hbe⟩

/-- A finite actual proof in a point theory supplies a single finite
    conjunction of its varying native grants and an actual derivation
    of the conclusion from that conjunction over the fixed V0 base. -/
theorem finite_point_conj (p q : Nat) (u : ResourcePoint) (z : FullFormula)
    (h : Provable (closedTwoPrime p q u.1 u.2 0) z) :
    ∃ L : List SideProbe, u∈conjRegion L ∧
      Provable (closedSeed V0.Axiom) (.implies (usedConj p q L) z) := by
  obtain ⟨W,hW,hD⟩:=derives_finite_support h
  obtain ⟨L,hL,hr⟩:=finite_probe_support p q u W hW
  let θ:=usedConj p q L
  have hD' : Provable (fun x=>closedSeed V0.Axiom x ∨ x=θ) z := by
    apply derives_replace _ hD
    intro x hx
    rcases hr x hx with hb|⟨a,ha,rfl⟩
    · exact .axiomOf (Or.inl hb)
    · exact conjunction_elim _ (List.mem_map_of_mem ha) (.axiomOf (Or.inr rfl))
  have hctx : Derives (closedSeed V0.Axiom) [θ] z :=
    axiom_to_closed_context (usedConj_stable p q L) hD'
  exact ⟨L,hL,.impI hctx⟩

/-- Parameter compactness selects finitely many actual proof-support
    conjunctions. There is no uniform proof-size assumption. -/
theorem compact_finite_support (p q : Nat) (A : Set ResourcePoint) (hA : IsCompact A)
    (z : FullFormula) (hz : compactCommon p q A z) :
    ∃ rows : List (List SideProbe),
      (∀ u∈A,∃ L∈rows,u∈conjRegion L) ∧
      ∀ L∈rows,Provable (closedSeed V0.Axiom) (.implies (usedConj p q L) z) := by
  classical
  let ProofRow := {L : List SideProbe // Provable (closedSeed V0.Axiom) (.implies (usedConj p q L) z)}
  let U : ProofRow→Set ResourcePoint := fun r=>conjRegion r.val
  have hc : A⊆⋃ r,U r := by
    intro u hu
    obtain ⟨L,hL,hD⟩:=finite_point_conj p q u z (hz u hu).2
    exact mem_iUnion.mpr ⟨⟨L,hD⟩,hL⟩
  obtain ⟨K,hK⟩:=hA.elim_finite_subcover U (fun r=>conjRegion_open r.val) hc
  refine ⟨K.toList.map Subtype.val,?_,?_⟩
  · intro u hu
    obtain ⟨r,hr,h⟩:=mem_iUnion₂.mp (hK hu)
    exact ⟨r.val,List.mem_map.mpr ⟨r,Finset.mem_toList.mpr hr,rfl⟩,h⟩
  · intro L hL
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hL
    exact r.property

theorem disjunction_imp_result {T : Theory} {Γ : List FullFormula} (L : List FullFormula)
    (z : FullFormula) (h : Derives T Γ (disjunction L))
    (hL : ∀ a∈L,Derives T Γ (.implies a z)) : Derives T Γ z := by
  induction L generalizing Γ with
  | nil=>exact .falseE h
  | cons a L ih =>
    apply Derives.orE h
    · exact .impE (.weakening (fun x hx=>List.mem_cons_of_mem _ hx) (hL a (by simp)))
        (.hyp (by simp))
    · apply ih (.hyp (by simp))
      intro b hb
      exact .weakening (fun x hx=>List.mem_cons_of_mem _ hx) (hL b (by simp [hb]))

theorem usedDNF_intro (p q : Nat) (u : ResourcePoint) (rows : List (List SideProbe))
    (h : ∃ L∈rows,u∈conjRegion L) :
    Provable (closedTwoPrime p q u.1 u.2 0) (usedDNF p q rows) := by
  obtain ⟨L,hL,hA⟩:=h
  apply disjunction_insert _ (List.mem_map_of_mem hL)
  apply conjunction_intro
  intro z hz
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
  exact .axiomOf (sideGrant_ax p q u.1 u.2 0 a (hA a ha))

/-- Explicit finite positive DNF axiom presentation, no infinitary
    formulas. The compact clause refinement follows by finite logical
    distribution into CNF, isolated separately. -/
def commonDNFSeed (p q : Nat) (A : Set ResourcePoint) : Theory :=
  fun z=>closedSeed V0.Axiom z ∨ ∃ rows : List (List SideProbe),
    (∀ u∈A,∃ L∈rows,u∈conjRegion L) ∧ z=usedDNF p q rows

theorem compact_common_DNF_presentation (p q : Nat) (A : Set ResourcePoint) (hA : IsCompact A)
    (hne : A.Nonempty) (z : FullFormula) :
    compactCommon p q A z ↔ fullScoped 0 0 z ∧ Provable (commonDNFSeed p q A) z := by
  constructor
  · intro hz
    have hs : fullScoped 0 0 z := by
      obtain ⟨u,hu⟩:=hne
      exact (hz u hu).1
    obtain ⟨rows,hcover,hL⟩:=compact_finite_support p q A hA z hz
    refine ⟨hs,?_⟩
    apply disjunction_imp_result (rows.map (usedConj p q)) z
      (.axiomOf (Or.inr ⟨rows,hcover,rfl⟩))
    intro a ha
    obtain ⟨L,hL',rfl⟩:=List.mem_map.mp ha
    exact derives_mono (fun _ h=>Or.inl h) (hL L hL')
  · rintro ⟨hs,hd⟩ u hu
    refine ⟨hs,derives_replace ?_ hd⟩
    rintro w (hw|⟨rows,hcover,rfl⟩)
    · obtain ⟨v,hv,rfl⟩:=hw
      exact .axiomOf ⟨v,Or.inl hv,rfl⟩
    · exact usedDNF_intro p q u rows (hcover u hu)

#print axioms conjRegion_open
#print axioms usedConj_stable
#print axioms usedDNF_stable
#print axioms closedMixed_split_ax
#print axioms finite_probe_support
#print axioms finite_point_conj
#print axioms compact_finite_support
#print axioms disjunction_imp_result
#print axioms usedDNF_intro
#print axioms compact_common_DNF_presentation
end
end ATG.GuardedResourcePrograms
