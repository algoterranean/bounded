import LiteralHenkinCompleteness
import PaperIIIDeductiveLattice

namespace ATG.TwoSorted
open FullFormula ATG.GuardedResourcePrograms

/-- Admissible removal of a universal binder in empty context by first
    instantiating a fresh variable, then capture-avoiding substitution.
    This works because the axiom theory is closed. -/
theorem derives_allN_body {T : Theory} (hc : ∀ z,T z→fullScoped 0 0 z)
    {p : FullFormula} (h : Provable T (.allN p)) : Provable T p := by
  let k:=fullScopeBound p
  have hp : fullScoped (k+1) k p := full_scope_checked p (Nat.le_succ _) le_rfl
  have hd := derives_subst hc (Derives.allNE (.var k) h) (freshN k) id
  simpa only [List.map_nil,freshN_inst k k p hp] using hd

theorem derives_allS_body {T : Theory} (hc : ∀ z,T z→fullScoped 0 0 z)
    {p : FullFormula} (h : Provable T (.allS p)) : Provable T p := by
  let k:=fullScopeBound p
  have hp : fullScoped k (k+1) p := full_scope_checked p le_rfl (Nat.le_succ _)
  have hd := derives_subst hc (Derives.allSE k h) NTerm.var (freshS k)
  simpa only [List.map_nil,freshS_inst k k p hp] using hd

theorem derives_closeN {T : Theory} {p : FullFormula} (h : Provable T p) (k : Nat) :
    Provable T (closeN k p) := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact .allNI ih

theorem derives_closeS {T : Theory} {p : FullFormula} (h : Provable T p) (k : Nat) :
    Provable T (closeS k p) := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact .allSI ih

theorem derives_closeN_body {T : Theory} (hc : ∀ z,T z→fullScoped 0 0 z)
    (p : FullFormula) (k : Nat) (h : Provable T (closeN k p)) : Provable T p := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact ih (derives_allN_body hc h)

theorem derives_closeS_body {T : Theory} (hc : ∀ z,T z→fullScoped 0 0 z)
    (p : FullFormula) (k : Nat) (h : Provable T (closeS k p)) : Provable T p := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact ih (derives_allS_body hc h)

def closeTheory (T : Theory) : Theory := fun q=>∃ p,T p ∧ q=universalClose p

theorem closeTheory_closed (T : Theory) : ∀ q,closeTheory T q→fullScoped 0 0 q := by
  rintro q ⟨p,hp,rfl⟩
  exact universalClose_closed p

theorem closeTheory_provable (T : Theory) (p : FullFormula) :
    Provable T p ↔ Provable (closeTheory T) p := by
  constructor
  · intro h
    apply derives_replace (U:=closeTheory T) (T:=T) ?_ h
    intro q hq
    have H : Provable (closeTheory T) (universalClose q) := .axiomOf ⟨q,hq,rfl⟩
    exact derives_closeS_body (closeTheory_closed T) q _ (derives_closeN_body (closeTheory_closed T) _ _ H)
  · intro h
    apply derives_replace (U:=T) (T:=closeTheory T) ?_ h
    rintro q ⟨p,hp,rfl⟩
    exact derives_closeN (derives_closeS (.axiomOf hp) _) _

theorem closeTheory_models (T : Theory) (M : Model) : Satisfies M T ↔ Satisfies M (closeTheory T) := by
  constructor
  · intro h q hq n s
    obtain ⟨p,hp,rfl⟩:=hq
    exact theorem_sound (derives_closeN (derives_closeS (.axiomOf hp) _) _) M h n s
  · intro h p hp n s
    exact universalClose_elim M p n n s s (h _ ⟨p,hp,rfl⟩ n s)

/-- Actual syntactic completeness of the literal custom calculus for
    arbitrary axiom families and formulas, including open axioms given
    their stipulated universal-environment interpretation. -/
theorem literal_complete (T : Theory) (p : FullFormula) :
    Provable T p ↔ ∀ M : Model.{0,0},Satisfies M T→∀ n s,Holds M n s p := by
  constructor
  · intro h M hM n s; exact theorem_sound h M hM n s
  · intro h
    apply (closeTheory_provable T p).mpr
    have hd : Provable (closeTheory T) (universalClose p) := by
      apply (literal_closed_complete _ (closeTheory_closed T) _ (universalClose_closed p)).mpr
      intro M hM n s
      have hh := h M ((closeTheory_models T M).mpr hM)
      have hS (k : Nat) : ∀ n s,Holds M n s (closeS k p) := by
        induction k with
        | zero=>exact hh
        | succ k ih=>exact fun n s x=>ih n (push x s)
      have hN (q : FullFormula) (hq : ∀ n s,Holds M n s q) (k : Nat) :
          ∀ n s,Holds M n s (closeN k q) := by
        induction k with
        | zero=>exact hq
        | succ k ih=>exact fun n s x=>ih (push x n) s
      exact hN _ (hS _) _ n s
    exact derives_closeS_body (closeTheory_closed T) p _
      (derives_closeN_body (closeTheory_closed T) _ _ hd)

theorem literal_semanticClosed_eq_syntacticClosed_all (T : Theory) :
    semanticClosed T=syntacticClosed T := by
  funext p
  exact propext (and_congr Iff.rfl (literal_complete T p).symm)

end ATG.TwoSorted
#print axioms ATG.TwoSorted.closeTheory_provable
#print axioms ATG.TwoSorted.closeTheory_models
#print axioms ATG.TwoSorted.literal_complete
#print axioms ATG.TwoSorted.literal_semanticClosed_eq_syntacticClosed_all
