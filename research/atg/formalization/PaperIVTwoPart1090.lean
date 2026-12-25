import PaperIVUnaryPair1090
import PaperIVPrimeSearch1081
namespace ATG.PaperIVTwoPart1090
open ATG.PaperIVUnaryPair1090 ATG.PaperIVUnaryModArith1090
open ATG.PaperIVSmallRemainder1088 ATG.PaperIVPrimeConstruct1081

/-- Actual unary pairing: each pair emits one quotient cell, and
an odd terminal singleton sets the parity bit. -/
def half : List Unit → List Unit × Bool
  | [] => ([],false)
  | [_] => ([],true)
  | _::_::xs => let h := half xs; (()::h.1,h.2)

theorem half_exact (x : List Unit) :
    (half x).1.length=x.length/2 ∧ ((half x).2=true ↔ x.length%2=1) := by
  induction x using List.twoStepInduction with
  | nil => simp [half]
  | singleton a => simp [half]
  | cons_cons a b xs ih =>
    obtain ⟨h1,h2⟩ := ih
    simp only [half,List.length_cons]
    refine ⟨?_,?_⟩
    · rw [h1]; omega
    · rw [h2]; omega

/-- Compute the largest power of two dividing a positive unary input.
At each even split, double the recursively returned unary factor. The
fuel is unary, and a valid call halves a positive even input each time. -/
def twoPart : List Unit → List Unit → ResidueRun
  | [],_ => ⟨[()],1⟩
  | _::fs,x =>
    let h := half x
    let cost := 8*(x.length+1)+1
    if h.2 then ⟨[()],cost⟩ else
    let a := twoPart fs h.1
    ⟨a.value++a.value,a.ticks+cost⟩

theorem twoPart_exact (fuel x : List Unit) (hx : 0<x.length) (hf : x.length≤fuel.length) :
    (twoPart fuel x).value.length=2^(x.length.factorization 2) ∧
      (twoPart fuel x).value.length≤x.length ∧
      (twoPart fuel x).ticks≤(fuel.length+1)*(8*(x.length+1)+1) := by
  induction fuel generalizing x with
  | nil => simp at hf; subst x; simp at hx
  | cons f fs ih =>
    obtain ⟨hh,hpar⟩ := half_exact x
    by_cases ho : (half x).2=true
    · have hm : x.length%2=1 := hpar.1 ho
      have hnd : ¬2∣x.length := by rw [Nat.dvd_iff_mod_eq_zero,hm]; decide
      have hf0 := Nat.factorization_eq_zero_of_not_dvd hnd
      change (if (half x).2 then (⟨[()],8*(x.length+1)+1⟩ : ResidueRun) else _).value.length = _ ∧ _
      rw [if_pos ho]
      refine ⟨by simp [hf0],?_,?_⟩
      · rw [twoPart,if_pos ho]; simp; omega
      · rw [twoPart,if_pos ho]
        change 8*(x.length+1)+1≤(fs.length+1+1)*(8*(x.length+1)+1)
        exact Nat.le_mul_of_pos_left _ (by omega)
    · have he : (half x).2=false := Bool.eq_false_iff.mpr ho
      have HM : x.length%2=0 := by have hn : x.length%2≠1 := fun h => ho (hpar.2 h); omega
      have hhpos : 0<(half x).1.length := by rw [hh]; omega
      have hhf : (half x).1.length≤fs.length := by rw [hh]; simp at hf; omega
      have hhalf : x.length=2*(half x).1.length := by rw [hh]; omega
      have hfac : x.length.factorization 2 = 1+((half x).1.length.factorization 2) := by
        rw [hhalf,Nat.factorization_mul (by decide : (2:Nat)≠0) (by omega : (half x).1.length≠0),Finsupp.add_apply,Nat.Prime.factorization_self Nat.prime_two]
      obtain ⟨hv,hl,ht⟩ := ih _ hhpos hhf
      simp only [twoPart,he,Bool.false_eq_true,if_false,List.length_append]
      refine ⟨?_,?_,?_⟩
      · rw [hv,hfac,pow_add,pow_one]; omega
      · rw [hhalf] at *
        omega
      · have hm := Nat.mul_le_mul_left (fs.length+1)
          (show 8*((half x).1.length+1)+1≤8*(x.length+1)+1 by omega)
        change (twoPart fs (half x).1).ticks+(8*(x.length+1)+1)≤_
        rw [List.length_cons,Nat.add_mul,one_mul]
        exact Nat.add_le_add_right (ht.trans hm) _

#print axioms half_exact
#print axioms twoPart_exact
end ATG.PaperIVTwoPart1090
