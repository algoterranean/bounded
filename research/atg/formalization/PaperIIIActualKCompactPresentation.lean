import PaperIIIActualKCompactOrder

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms ATGPaperIII ATG.PaperIIICatalan ATGPaperIIIInterpreterGrant
open Set
noncomputable section

def KConjRegion (L:List KAtom) : Set ResourcePoint := {u | ∀ a∈L,u∈KProbeRegion a}
def KUsedConj (p:Nat) (L:List KAtom) : FullFormula := conjunction (L.map (KAtom.formula p))
def KUsedDNF (p:Nat) (rows:List (List KAtom)) : FullFormula := disjunction (rows.map (KUsedConj p))

theorem KConjRegion_open (L:List KAtom) : IsOpen (KConjRegion L) := by
  induction L with
  | nil =>
    have he:KConjRegion []=univ:=by ext u; simp [KConjRegion]
    rw [he];exact isOpen_univ
  | cons a L ih =>
    have he:KConjRegion (a::L)=KProbeRegion a∩KConjRegion L:=by ext u;simp [KConjRegion];tauto
    rw [he];exact (KProbeRegion_open a).inter ih

theorem KUsedConj_stable (p:Nat) (L:List KAtom) : ShiftStable (KUsedConj p L) := by
  apply conjunction_stable
  intro z hz
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
  exact (closed_iff_shiftStable _).mp (KAtom_closed p a)

theorem KClosed_split_ax (p:Nat) (u:ResourcePoint) (z:FullFormula)
    (hz:closedSeed (actualKCut p u.1 u.2) z) :
    closedSeed V0.Axiom z ∨ ∃ a:KAtom,u∈KProbeRegion a ∧ KAtom.formula p a=z := by
  obtain ⟨w,hw,rfl⟩:=hz
  rcases hw with h|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,ha,hd,had,hr,rfl⟩
  · exact Or.inl ⟨w,h,rfl⟩
  · exact Or.inr ⟨(false,⟨k,a,d,ha,had.le⟩),hr,rfl⟩
  · exact Or.inr ⟨(true,⟨0,a,d,ha,had.le⟩),hr,rfl⟩

theorem KFinite_probe_support (p:Nat) (u:ResourcePoint) (L:List FullFormula)
    (hL:∀ z∈L,closedSeed (actualKCut p u.1 u.2) z) :
    ∃ P:List KAtom,u∈KConjRegion P ∧
      ∀ z∈L,closedSeed V0.Axiom z ∨ ∃ a∈P,KAtom.formula p a=z := by
  induction L with
  | nil=>exact ⟨[],by simp [KConjRegion],by simp⟩
  | cons z L ih=>
    obtain ⟨P,hP,hrest⟩:=ih (fun w hw=>hL w (by simp [hw]))
    rcases KClosed_split_ax p u z (hL z (by simp)) with hz|⟨a,ha,he⟩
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
          · exact Or.inr ⟨b,by simp [hb],hbe⟩

theorem KFinite_point_conj (p:Nat) (u:ResourcePoint) (z:FullFormula)
    (h:Provable (actualKCut p u.1 u.2) z) :
    ∃ L:List KAtom,u∈KConjRegion L ∧
      Provable (closedSeed V0.Axiom) (.implies (KUsedConj p L) z) := by
  obtain ⟨W,hW,hD⟩:=derives_finite_support ((closedSeed_provable_actual _ _).mpr h)
  obtain ⟨L,hL,hr⟩:=KFinite_probe_support p u W hW
  let θ:=KUsedConj p L
  have hD':Provable (fun x=>closedSeed V0.Axiom x ∨ x=θ) z:=by
    apply derives_replace _ hD
    intro x hx
    rcases hr x hx with hb|⟨a,ha,rfl⟩
    · exact .axiomOf (Or.inl hb)
    · exact conjunction_elim _ (List.mem_map_of_mem ha) (.axiomOf (Or.inr rfl))
  have hctx:Derives (closedSeed V0.Axiom) [θ] z :=
    axiom_to_closed_context (KUsedConj_stable p L) hD'
  exact ⟨L,hL,.impI hctx⟩

theorem KCompact_finite_support (p:Nat) (A:Set ResourcePoint) (hA:IsCompact A)
    (z:FullFormula) (hz:KCompactCommon p A z) :
    ∃ rows:List (List KAtom),(∀ u∈A,∃ L∈rows,u∈KConjRegion L) ∧
      ∀ L∈rows,Provable (closedSeed V0.Axiom) (.implies (KUsedConj p L) z) := by
  classical
  let ProofRow:={L:List KAtom // Provable (closedSeed V0.Axiom) (.implies (KUsedConj p L) z)}
  let U:ProofRow→Set ResourcePoint:=fun r=>KConjRegion r.val
  have hc:A⊆⋃ r,U r:=by
    intro u hu
    obtain ⟨L,hL,hD⟩:=KFinite_point_conj p u z (hz u hu).2
    exact mem_iUnion.mpr ⟨⟨L,hD⟩,hL⟩
  obtain ⟨K,hK⟩:=hA.elim_finite_subcover U (fun r=>KConjRegion_open r.val) hc
  refine ⟨K.toList.map Subtype.val,?_,?_⟩
  · intro u hu
    obtain ⟨r,hr,h⟩:=mem_iUnion₂.mp (hK hu)
    exact ⟨r.val,List.mem_map.mpr ⟨r,Finset.mem_toList.mpr hr,rfl⟩,h⟩
  · intro L hL
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hL
    exact r.property

def KProbeChoices : List (List KAtom)→List (List KAtom)
  | []=>[[]]
  | r::rs=>r.flatMap (fun a=>(KProbeChoices rs).map (List.cons a))

theorem KProbeChoices_mapped (p:Nat) (rows:List (List KAtom)) (C:List FullFormula)
    (hC:C∈choiceClauses (rows.map (List.map (KAtom.formula p)))) :
    ∃ L∈KProbeChoices rows,L.map (KAtom.formula p)=C := by
  induction rows generalizing C with
  | nil=>
    have h':C=[]:=by simpa [choiceClauses] using hC
    exact ⟨[],by simp [KProbeChoices],by simp [h']⟩
  | cons r rs ih=>
    obtain ⟨a,ha,hC'⟩:=List.mem_flatMap.mp hC
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha
    obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hC'
    obtain ⟨L,hL,hmap⟩:=ih D hD
    exact ⟨z::L,List.mem_flatMap.mpr ⟨z,hz,List.mem_map_of_mem hL⟩,by simp [hmap]⟩

theorem KProbeChoice_hits {rows:List (List KAtom)} {C row:List KAtom}
    (hC:C∈KProbeChoices rows) (hr:row∈rows) : ∃ a∈row,a∈C := by
  induction rows generalizing C row with
  | nil=>simp at hr
  | cons r rs ih=>
    obtain ⟨a,ha,hC'⟩:=List.mem_flatMap.mp hC
    obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hC'
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨a,ha,by simp⟩
    · obtain ⟨b,hb,hb'⟩:=ih hD hr
      exact ⟨b,hb,by simp [hb']⟩

def KCommonClauseSeed (p:Nat) (A:Set ResourcePoint) : Theory :=
  fun z=>closedSeed V0.Axiom z ∨ ∃ L:List KAtom,
    (∀ u∈A,∃ a∈L,u∈KProbeRegion a) ∧ z=disjunction (L.map (KAtom.formula p))

theorem KCompact_common_clause_presentation (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A:Set ResourcePoint) (hA:IsCompact A) (hne:A.Nonempty)
    (hproper:∀ u∈A,KProper u) (z:FullFormula) :
    KCompactCommon p A z ↔ fullScoped 0 0 z ∧ Provable (KCommonClauseSeed p A) z := by
  constructor
  · intro hz
    have hs:fullScoped 0 0 z:=by
      obtain ⟨u,hu⟩:=hne
      exact (hz u hu).1
    obtain ⟨rows,hcover,hL⟩:=KCompact_finite_support p A hA z hz
    have hd:Provable (KCommonClauseSeed p A) (KUsedDNF p rows):=by
      have hshape:KUsedDNF p rows=disjunction ((rows.map (List.map (KAtom.formula p))).map conjunction):=by
        simp [KUsedDNF,List.map_map,Function.comp_def];rfl
      rw [hshape]
      apply derive_DNF_of_choiceCNF (rows.map (List.map (KAtom.formula p)))
      intro C hC
      obtain ⟨L,hLC,rfl⟩:=KProbeChoices_mapped p rows C hC
      refine .axiomOf (Or.inr ⟨L,?_,rfl⟩)
      intro u hu
      obtain ⟨R,hR,hgood⟩:=hcover u hu
      obtain ⟨a,ha,hLa⟩:=KProbeChoice_hits hLC hR
      exact ⟨a,hLa,hgood a ha⟩
    refine ⟨hs,disjunction_imp_result (rows.map (KUsedConj p)) z hd ?_⟩
    intro a ha
    obtain ⟨L,hL',rfl⟩:=List.mem_map.mp ha
    exact derives_mono (fun _ h=>Or.inl h) (hL L hL')
  · rintro ⟨hs,hd⟩ u hu
    refine ⟨hs,derives_replace ?_ hd⟩
    rintro w (hw|⟨L,hcover,rfl⟩)
    · obtain ⟨v,hv,rfl⟩:=hw
      exact universalClose_provable _ (.axiomOf (Or.inl hv))
    · exact ((KPointClosed_clause p q hpq u (hproper u hu) L).mpr (hcover u hu)).2

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.KConjRegion_open
#print axioms ATGPaperIIIActualMixedCut.KUsedConj_stable
#print axioms ATGPaperIIIActualMixedCut.KClosed_split_ax
#print axioms ATGPaperIIIActualMixedCut.KFinite_probe_support
#print axioms ATGPaperIIIActualMixedCut.KFinite_point_conj
#print axioms ATGPaperIIIActualMixedCut.KCompact_finite_support
#print axioms ATGPaperIIIActualMixedCut.KProbeChoices_mapped
#print axioms ATGPaperIIIActualMixedCut.KProbeChoice_hits
#print axioms ATGPaperIIIActualMixedCut.KCompact_common_clause_presentation
