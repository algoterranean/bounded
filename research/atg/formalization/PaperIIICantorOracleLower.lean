import PaperIIICantorActualFiniteQueries
import Mathlib.Computability.TuringDegree

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open scoped Computability
noncomputable section

/-- Characteristic oracle for a set of natural numbers, and the exact
Gödel-coded closed theorem set. Invalid syntax codes are not members. -/
def setOracle (S : Set Nat) : Nat →. Nat := by
  classical
  exact fun n=>Part.some (if n∈S then 1 else 0)
def actualTheoremCodes (T : Theory) : Set Nat :=
  {n | ∃ z, T z ∧ n=godelFull z}
def theoremOracle (T : Theory) : Nat →. Nat := setOracle (actualTheoremCodes T)

theorem actualTheoremCodes_exact (T:Theory) (z:FullFormula) :
    godelFull z∈actualTheoremCodes T ↔ T z := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact godelFull_injective h ▸ hw
  · intro h
    exact ⟨z,h,rfl⟩

theorem cantorFiber_index_code_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) (n:Nat) :
    godelFull (boxFormula p q (indexBox n))∈actualTheoremCodes (cantorFiberTheory p q S) ↔ n∉S :=
  (actualTheoremCodes_exact _ _).trans (cantorFiber_index_theorem_iff p q hpq S n)

theorem primitive_oracle_comp {f : Nat→Nat} {g : Nat→.Nat} (hf : Primrec f) :
    (fun n=>g (f n)) ≤ᵀ g := by
  have hh : (fun n=>Part.some (f n)) ≤ᵀ g :=
    (Partrec.nat_iff.mp hf.to_comp.partrec).turingReducible
  have h := RecursiveIn.comp (TuringReducible.refl g) hh
  have he : (fun n=> (Part.some (f n)).bind g) = (fun n=>g (f n)) := by
    funext n
    exact Part.bind_some _ _
  exact he ▸ h

/-- Genuine Mathlib Turing reduction, not simply a finite-use observation:
the selection S is uniformly recoverable from the entire actual theorem
set via one primitive-recursive closed query and one bit flip. -/
theorem cantorFiber_selection_turing_lower (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) : setOracle S ≤ᵀ theoremOracle (cantorFiberTheory p q S) := by
  classical
  let g := theoremOracle (cantorFiberTheory p q S)
  let f := fun n=>godelFull (boxFormula p q (indexBox n))
  have hq : (fun n=>g (f n)) ≤ᵀ g := primitive_oracle_comp (cantorFiber_index_primitive p q)
  have hb : (fun n=>Part.some (1-n)) ≤ᵀ g :=
    (Partrec.nat_iff.mp ((Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp.partrec)).turingReducible
  have hc := RecursiveIn.comp hb hq
  have hfun : (fun n=> (g (f n)).bind (fun x=>Part.some (1-x))) = setOracle S := by
    funext n
    have he:=cantorFiber_index_code_iff p q hpq S n
    by_cases hn:n∈S
    · have hnot : f n∉actualTheoremCodes (cantorFiberTheory p q S) := fun h=>((he.mp h) hn)
      change (Part.some (if f n∈actualTheoremCodes (cantorFiberTheory p q S) then 1 else 0)).bind _ = _
      simp [setOracle,hn,hnot,Part.bind_some]
    · have hy : f n∈actualTheoremCodes (cantorFiberTheory p q S) := he.mpr hn
      change (Part.some (if f n∈actualTheoremCodes (cantorFiberTheory p q S) then 1 else 0)).bind _ = _
      simp [setOracle,hn,hy,Part.bind_some]
  exact hfun ▸ hc

#print axioms actualTheoremCodes_exact
#print axioms cantorFiber_index_code_iff
#print axioms primitive_oracle_comp
#print axioms cantorFiber_selection_turing_lower
end
end ATG.GuardedResourcePrograms
