import TwoSortedProof

/- Literal natural-deduction proof of distributivity on theories of closed
   sentences, expressed with explicit syntactic shift stability. -/
namespace ATG.TwoSorted
open FullFormula

def ShiftStable (p : FullFormula) : Prop := weakN p = p ∧ weakS p = p

theorem derives_replace {T U : Theory} (hTU : ∀ p, T p → Derives U [] p)
    {Γ : List FullFormula} {p : FullFormula} (d : Derives T Γ p) :
    Derives U Γ p := by
  induction d with
  | hyp h => exact .hyp h
  | axiomOf h => exact .weakening (by simp) (hTU _ h)
  | weakening h _ ih => exact .weakening h ih
  | truthI => exact .truthI
  | falseE _ ih => exact .falseE ih
  | andI _ _ ih iq => exact .andI ih iq
  | andEL _ ih => exact .andEL ih
  | andER _ ih => exact .andER ih
  | orIL _ ih => exact .orIL ih
  | orIR _ ih => exact .orIR ih
  | orE _ _ _ ih ip iq => exact .orE ih ip iq
  | impI _ ih => exact .impI ih
  | impE _ _ ih iq => exact .impE ih iq
  | notI _ ih => exact .notI ih
  | notE _ _ ih iq => exact .notE ih iq
  | classicalE _ ih => exact .classicalE ih
  | allNI _ ih => exact .allNI ih
  | allNE t _ ih => exact .allNE t ih
  | someNI t _ ih => exact .someNI t ih
  | someNE _ _ ih iq => exact .someNE ih iq
  | allSI _ ih => exact .allSI ih
  | allSE i _ ih => exact .allSE i ih
  | someSI i _ ih => exact .someSI i ih
  | someSE _ _ ih iq => exact .someSE ih iq
  | eqNI t => exact .eqNI t
  | eqNE p _ _ ih iq => exact .eqNE p ih iq
  | eqSI i => exact .eqSI i
  | eqSE p _ _ ih iq => exact .eqSE p ih iq
  | boundedUnfold _ ih => exact .boundedUnfold ih
  | boundedFold _ ih => exact .boundedFold ih

theorem axiom_to_closed_context {T : Theory} {a : FullFormula} (ha : ShiftStable a)
    {Γ : List FullFormula} {p : FullFormula} (d : Derives (fun p => T p ∨ p=a) Γ p) :
    Derives T (Γ++[a]) p := by
  induction d with
  | hyp h => exact .hyp (List.mem_append.2 (Or.inl h))
  | axiomOf h =>
    rcases h with ht|rfl
    · exact .axiomOf ht
    · exact .hyp (List.mem_append.2 (Or.inr (by simp)))
  | weakening h _ ih =>
    exact .weakening (fun q hq => List.mem_append.2 ((List.mem_append.1 hq).elim
      (fun hx => Or.inl (h q hx)) Or.inr)) ih
  | truthI => exact .truthI
  | falseE _ ih => exact .falseE ih
  | andI _ _ ih iq => exact .andI ih iq
  | andEL _ ih => exact .andEL ih
  | andER _ ih => exact .andER ih
  | orIL _ ih => exact .orIL ih
  | orIR _ ih => exact .orIR ih
  | orE _ _ _ ih ip iq => exact .orE ih ip iq
  | impI _ ih => exact .impI ih
  | impE _ _ ih iq => exact .impE ih iq
  | notI _ ih => exact .notI ih
  | notE _ _ ih iq => exact .notE ih iq
  | classicalE _ ih => exact .classicalE ih
  | allNI _ ih =>
    apply Derives.allNI
    simpa [List.map_append,ha.1] using ih
  | allNE t _ ih => exact .allNE t ih
  | someNI t _ ih => exact .someNI t ih
  | someNE _ _ ih iq =>
    apply Derives.someNE ih
    simpa [List.map_append,ha.1] using iq
  | allSI _ ih =>
    apply Derives.allSI
    simpa [List.map_append,ha.2] using ih
  | allSE i _ ih => exact .allSE i ih
  | someSI i _ ih => exact .someSI i ih
  | someSE _ _ ih iq =>
    apply Derives.someSE ih
    simpa [List.map_append,ha.2] using iq
  | eqNI t => exact .eqNI t
  | eqNE p _ _ ih iq => exact .eqNE p ih iq
  | eqSI i => exact .eqSI i
  | eqSE p _ _ ih iq => exact .eqSE p ih iq
  | boundedUnfold _ ih => exact .boundedUnfold ih
  | boundedFold _ ih => exact .boundedFold ih

def conjunction : List FullFormula → FullFormula
  | [] => .truth
  | a::as => .and a (conjunction as)

theorem conjunction_stable (L : List FullFormula)
    (h : ∀ p∈L, ShiftStable p) : ShiftStable (conjunction L) := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    constructor
    · change FullFormula.and (weakN a) (weakN (conjunction as)) = _
      rw [ha.1,hs.1]; rfl
    · change FullFormula.and (weakS a) (weakS (conjunction as)) = _
      rw [ha.2,hs.2]; rfl

theorem or_stable {p q : FullFormula} (hp : ShiftStable p) (hq : ShiftStable q) :
    ShiftStable (.or p q) := by
  constructor
  · change FullFormula.or (weakN p) (weakN q) = _
    rw [hp.1,hq.1]
  · change FullFormula.or (weakS p) (weakS q) = _
    rw [hp.2,hq.2]

theorem conjunction_intro {T : Theory} {Γ : List FullFormula} (L : List FullFormula)
    (h : ∀ p∈L, Derives T Γ p) : Derives T Γ (conjunction L) := by
  induction L with
  | nil => exact .truthI
  | cons a as ih =>
    exact .andI (h a (by simp)) (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

theorem conjunction_elim {T : Theory} {Γ : List FullFormula} (L : List FullFormula)
    {p : FullFormula} (hp : p∈L) (h : Derives T Γ (conjunction L)) : Derives T Γ p := by
  induction L with
  | nil => simp at hp
  | cons a as ih =>
    rcases List.mem_cons.1 hp with e|hm
    · subst p; exact .andEL h
    · exact ih hm (.andER h)

def ClosedDeductive (A : Theory) : Prop :=
  (∀ p, A p → ShiftStable p) ∧
  (∀ p, ShiftStable p → Derives A [] p → A p)

def dedJoin (A B : Theory) : Theory := fun p => Derives (fun q => A q ∨ B q) [] p
def dedMeet (A B : Theory) : Theory := fun p => A p ∧ B p

theorem finite_conj_branch {A C : Theory} (ha : ClosedDeductive A)
    {p : FullFormula} (h : dedJoin A C p) :
    ∃ a, A a ∧ Derives C [a] p := by
  classical
  obtain ⟨L,hL,hd⟩ := derives_finite_support h
  let AL := L.filter (fun q => decide (A q))
  let a := conjunction AL
  have hAL : ∀ q∈AL, A q := by
    intro q hq
    exact of_decide_eq_true (List.mem_filter.1 hq).2
  have hstable : ShiftStable a := conjunction_stable _ (fun q hq => ha.1 q (hAL q hq))
  have hAa : A a := ha.2 a hstable (conjunction_intro _ (fun q hq => .axiomOf (hAL q hq)))
  have hrep : Derives (fun q => C q ∨ q=a) [] p := by
    apply derives_replace _ hd
    intro q hq
    by_cases hA : A q
    · exact conjunction_elim AL (List.mem_filter.2 ⟨hq,by simp [hA]⟩)
        (.axiomOf (Or.inr rfl))
    · exact .axiomOf (Or.inl ((hL q hq).resolve_left hA))
  exact ⟨a,hAa,axiom_to_closed_context hstable hrep⟩

theorem literal_deductive_distributive {A B C : Theory}
    (ha : ClosedDeductive A) (hb : ClosedDeductive B) :
    dedJoin (dedMeet A B) C = dedMeet (dedJoin A C) (dedJoin B C) := by
  funext p
  apply propext
  constructor
  · intro h
    exact ⟨derives_mono (fun _ hp => hp.elim (fun h => Or.inl h.1) Or.inr) h,
      derives_mono (fun _ hp => hp.elim (fun h => Or.inl h.2) Or.inr) h⟩
  · rintro ⟨hA,hB⟩
    obtain ⟨a,haa,hap⟩ := finite_conj_branch ha hA
    obtain ⟨b,hbb,hbp⟩ := finite_conj_branch hb hB
    have hst := or_stable (ha.1 a haa) (hb.1 b hbb)
    have hab : dedMeet A B (.or a b) :=
      ⟨ha.2 _ hst (.orIL (.axiomOf haa)),hb.2 _ hst (.orIR (.axiomOf hbb))⟩
    exact .orE (.axiomOf (Or.inl hab))
      (derives_mono (fun _ hp => Or.inr hp) hap)
      (derives_mono (fun _ hp => Or.inr hp) hbp)

#print axioms derives_replace
#print axioms axiom_to_closed_context
#print axioms finite_conj_branch
#print axioms literal_deductive_distributive
end ATG.TwoSorted
