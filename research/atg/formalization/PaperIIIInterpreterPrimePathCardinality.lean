import PaperIIIInterpreterProperUnions
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic

namespace ATGPaperIIIInterpreterPrimePathCardinality
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant
open ATGPaperIIIInterpreterSyntacticChain ATGPaperIIIInterpreterModularStages
open ATGPaperIIIInterpreterProperUnions
noncomputable section

/-- Explicit rational parameter presentation of the manuscript path.
    The previously checked lower/upper strictness and density use its
    rational native scales; endpoints and midpoint are named exactly. -/
def primePath (p : Nat) (t : ℚ) : Theory :=
  if t≤0 then V0.Axiom
  else if t<1/2 then modLower p (2*t).num.toNat (2*t).den
  else if t=1/2 then modAnchor p
  else if t<1 then modUpper p (2*t-1).num.toNat (2*t-1).den
  else TV0Axiom

theorem primePath_zero (p : Nat) : primePath p 0=V0.Axiom := by simp [primePath]
theorem primePath_mid (p : Nat) : primePath p (1/2)=modAnchor p := by norm_num [primePath]
theorem primePath_one (p : Nat) : primePath p 1=TV0Axiom := by norm_num [primePath]

def PrimeIndex := {p : Nat // Nat.Prime p}

def primePathConseq (p : PrimeIndex) (t : ℚ) : Theory :=
  fun z=>Provable (primePath p.val t) z

theorem primePathConseq_injective : Function.Injective primePathConseq := by
  intro p q h
  apply Subtype.ext
  by_contra hpq
  letI : Fact p.val.Prime:=⟨p.property⟩
  letI : Fact q.val.Prime:=⟨q.property⟩
  have H := congrFun h (1/2)
  have H' : ProofIncl (modAnchor p.val) (modAnchor q.val) := by
    intro z hz
    have hE : Provable (modAnchor p.val) z=Provable (modAnchor q.val) z := by
      simpa only [primePathConseq,primePath_mid] using congrFun H z
    exact hE ▸ hz
  exact (anchor_incomparable p.val q.val hpq).1 H'

/-- Countably infinitely many distinct explicit rationally indexed theorem
    families, already distinguished at their prime modular midpoint. No
    assertion that every cross-stage pair of different paths is incomparable. -/
theorem primePathConseq_countably_infinite :
    (Set.range primePathConseq).Countable ∧ (Set.range primePathConseq).Infinite := by
  letI : Infinite PrimeIndex := Set.infinite_coe_iff.mpr Nat.infinite_setOf_prime
  letI : Countable PrimeIndex := Function.Injective.countable (f:=fun p : PrimeIndex=>p.val) Subtype.val_injective
  exact ⟨Set.countable_range _,Set.infinite_range_of_injective primePathConseq_injective⟩

end
end ATGPaperIIIInterpreterPrimePathCardinality
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePath_zero
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePath_mid
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePath_one
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePathConseq_injective
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePathConseq_countably_infinite
