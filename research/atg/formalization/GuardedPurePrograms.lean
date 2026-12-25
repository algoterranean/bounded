import GuardedRationalSeed

/-! The pure resource grammar consists of the actual guarded programs
without the complete modular-array constructor. Its interpretation is
independent of the auxiliary field characteristic, so the existing
distinct-prime finite avoidance theorem applies to every target prime.
The modulus parameter is a proof device only, not a hidden source grant. -/
namespace ATG.GuardedResourcePrograms
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.CoordinateResourcePrograms ATGPaperIIIModSyntax ATGPaperIIIModTheory
open ATGPaperIIITrace ATG.GuardedRationalScales
noncomputable section

def Pure : GProgram→Prop
  | .base | .input | .empty | .zero | .one | .nilN | .nilS => True
  | .add a b | .mul a b | .consN a b | .consS a b | .select _ _ a b |
      .nativePrefix _ a b => Pure a ∧ Pure b
  | .len a => Pure a
  | .comp _ a b c => Pure a ∧ Pure b ∧ Pure c
  | .primePrefix _ _ => False

theorem pure_run_irrelevant (m k : Nat) (H : Nat→Nat) (n : Nat) (X : List Bool)
    (g : GProgram) (hg : Pure g) :
    run m H n X g=run k H n X g := by
  induction g with
  | base | input | empty | zero | one | nilN | nilS => rfl
  | add a b ha hb => simp only [run,ha hg.1,hb hg.2]
  | mul a b ha hb => simp only [run,ha hg.1,hb hg.2]
  | consN a b ha hb => simp only [run,ha hg.1,hb hg.2]
  | consS a b ha hb => simp only [run,ha hg.1,hb hg.2]
  | select t f a b ha hb => simp only [run,ha hg.1,hb hg.2]
  | nativePrefix E a b ha hb => simp only [run,ha hg.1,hb hg.2]
  | len a ha => simp only [run,ha hg]
  | comp _ a b c ha hb hc => simp only [run,ha hg.1,hb hg.2.1,hc hg.2.2]
  | primePrefix a b ha hb => exact False.elim hg

theorem pure_budget_irrelevant (m k n : Nat) (g : GProgram) (hg : Pure g) :
    budget m n g=budget k n g := by
  induction g with
  | base | input | empty | zero | one | nilN | nilS => rfl
  | add a b ha hb => simp only [budget,ha hg.1,hb hg.2]
  | mul a b ha hb => simp only [budget,ha hg.1,hb hg.2]
  | consN a b ha hb => simp only [budget,ha hg.1,hb hg.2]
  | consS a b ha hb => simp only [budget,ha hg.1,hb hg.2]
  | select t f a b ha hb => simp only [budget,ha hg.1,hb hg.2]
  | nativePrefix E a b ha hb => simp only [budget,ha hg.1,hb hg.2]
  | len a ha => simp only [budget,ha hg]
  | comp _ a b c ha hb hc => simp only [budget,hc hg.2.2]
  | primePrefix a b ha hb => exact False.elim hg

/-- A common seed omitting a larger arbitrary prime modular grant,
    simultaneously against every actual pure guarded program. -/
theorem concrete_pure_rational_guarded_seed (q m : Nat) [Fact q.Prime]
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    let A := 2*a*e+b*d
    let B := a*e+2*b*d
    let L := 3*d*e
    let H := hostCap A L
    (∀ D,∀ᶠ i in (U : Filter Nat),∀ r x,
      x≤(2^((i+1)^L)+2)^D → Guard a d r x → r≤H (2^((i+1)^L))) ∧
    (∀ᶠ i in (U : Filter Nat),Guard b e (2^((i+1)^B)+q) (2^((i+1)^L))) ∧
    ∃ X : Nat→List Bool,
      (∀ i,(X i).length≤2^((i+1)^L)+2) ∧
      (∀ᶠ i in (U : Filter Nat),(X i).length=2^((i+1)^B)+q) ∧
      ∀ g : GProgram, Pure g → ∀ᶠ i in (U : Filter Nat),
        ¬ ModLocal q (2^((i+1)^B)+q) (trim (X i))
          (getS (run m H (2^((i+1)^L)) (X i) g)) := by
  let p := if q=2 then 3 else 2
  have hp : p.Prime := by
    unfold p
    split <;> decide
  letI : Fact p.Prime := ⟨hp⟩
  have hpq : p≠q := by
    unfold p
    split <;> omega
  obtain ⟨hcap,hguard,X,hXlen,hXtarget,havoid⟩ :=
    concrete_rational_guarded_seed p q hpq ha hd he hab hb
  refine ⟨hcap,hguard,X,hXlen,hXtarget,?_⟩
  intro g hg
  apply (havoid g).mono
  intro i hi
  rw [pure_run_irrelevant m p _ _ _ g hg]
  exact hi

#print axioms pure_run_irrelevant
#print axioms pure_budget_irrelevant
#print axioms concrete_pure_rational_guarded_seed
end
end ATG.GuardedResourcePrograms
