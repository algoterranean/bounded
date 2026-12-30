import Locator2620
import Length2604
namespace ATG.G2620
open ATG.G2604 (ell ell_le_iff)
open ATG.G2604 (ell ell_le_iff ell_pow2)
def powerTag (W : Nat→Bool) (M : Nat) (j : Nat) : Bool :=
  if j=2*M then false else
  if M≤j ∧ j<2*M then !(W (j-M)) else true
def predicate (W : Nat→Bool) (M i : Nat) : Bool :=
  let j:=ell i-1
  if i=2^j then powerTag W M j else true
theorem predicate_zero (W : Nat→Bool) (M : Nat) : predicate W M 0=true := by simp [predicate,ell]
theorem predicate_at_power (W : Nat→Bool) (M j : Nat) :
    predicate W M (2^j)=powerTag W M j := by
  simp [predicate,ell_pow2]
theorem inner_power_boundary (W : Nat→Bool) (M h : Nat)
    (ht:∀ j<h,predicate W M (2^j)=true) :
    ∀ i,prev h≤i → i<2^h → predicate W M i=true := by
  intro i hlo hhi
  by_cases he : i=2^(ell i-1)
  · have hx : ell i-1<h := by
      apply Nat.lt_of_not_ge
      intro hle
      have hp:=Nat.pow_le_pow_right (show 0<2 by decide) hle
      omega
    rw [he]
    exact ht _ hx
  · simp [predicate,he]
theorem ell_power_minus_one (h : Nat) : ell (2^h-1)=h := by
  have hh : ell (2^h-1)≤h := (ell_le_iff _ _).mpr (by have h:=Nat.two_pow_pos h;omega)
  apply Nat.le_antisymm hh
  cases h with
  | zero => omega
  | succ h =>
    apply Nat.le_of_not_gt
    intro hlt
    have hx : ell (2^(h+1)-1)≤h:=by omega
    have hy:2^(h+1)-1<2^h := (ell_le_iff _ _).mp hx
    rw [Nat.pow_succ] at hy
    have hp:=Nat.two_pow_pos h
    omega
/-- Least actual accepted witness exponent, with a guaranteed sentinel
false dyadic endpoint when there is no witness. -/
theorem witness_locator (W : Nat→Bool) (M w : Nat)
    (hM:0<M) (hw:w<M) (hv:W w=true) (least:∀ u<w,W u=false) :
    locate (predicate W M) (2^(2*M))=2^(M+w)-1 := by
  have hf : predicate W M (2^(M+w))=false := by
    rw [predicate_at_power]
    simp [powerTag,show M+w≠2*M by omega,show M≤M+w by omega,
      show M+w<2*M by omega,hv]
  have hall : ∀ j<M+w,predicate W M (2^j)=true := by
    intro j hj
    rw [predicate_at_power]
    by_cases h:j<M
    · simp [powerTag,show j≠2*M by omega,show ¬M≤j by omega]
    · have hh:j-M<w:=by omega
      simp [powerTag,show j≠2*M by omega,show M≤j by omega,
        show j<2*M by omega,least _ hh]
  exact locate_first_false_power _ _ _ (predicate_zero _ _)
    (Nat.pow_le_pow_right (by decide) (by omega)) hf hall (inner_power_boundary _ _ _ hall)
theorem witness_length (W : Nat→Bool) (M w : Nat)
    (hM:0<M) (hw:w<M) (hv:W w=true) (least:∀ u<w,W u=false) :
    ell (locate (predicate W M) (2^(2*M)))=M+w := by
  rw [witness_locator W M w hM hw hv least,ell_power_minus_one]
theorem sentinel_locator (W : Nat→Bool) (M : Nat) (hM:0<M)
    (hn:∀ w<M,W w=false) :
    locate (predicate W M) (2^(2*M))=2^(2*M)-1 := by
  have hf : predicate W M (2^(2*M))=false := by simp [predicate_at_power,powerTag]
  have hall : ∀ j<2*M,predicate W M (2^j)=true := by
    intro j hj
    rw [predicate_at_power]
    by_cases h:j<M
    · simp [powerTag,show j≠2*M by omega,show ¬M≤j by omega]
    · have hh:j-M<M:=by omega
      simp [powerTag,show j≠2*M by omega,show M≤j by omega,hj,hn _ hh]
  exact locate_first_false_power _ _ _ (predicate_zero _ _) (Nat.le_refl _) hf hall
    (inner_power_boundary _ _ _ hall)
#print axioms witness_length
#print axioms sentinel_locator
end ATG.G2620
namespace ATG.G2620
open ATG.G2604 (ell ell_le_iff)
def paramCap (i : Nat) := 2^(ell i+1)
def witnessBase (p : Nat) := 2^(ell p+1)
def actualPredicate (P : Nat→Nat→Bool) (p i : Nat) :=
  predicate (P p) (witnessBase p) i
def localPredicate (P : Nat→Nat→Bool) (i z : Nat) :=
  if paramCap i≤z then true else actualPredicate P z i
theorem two_gt (n : Nat) : n<2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ]; omega
theorem localPredicate_exact (P : Nat→Nat→Bool) (p i : Nat) :
    localPredicate P i (min (paramCap i) p)=actualPredicate P p i := by
  unfold localPredicate
  by_cases h:p<paramCap i
  · rw [Nat.min_eq_right (Nat.le_of_lt h),if_neg (by omega : ¬paramCap i≤p)]
  · have hp:paramCap i≤p:=by omega
    rw [Nat.min_eq_left hp,if_pos (Nat.le_refl _)]
    have hlen : ell i+1<ell p := by
      apply Nat.lt_of_not_ge
      intro hl
      have hh: p<2^(ell i+1):=(ell_le_iff p (ell i+1)).mp hl
      exact Nat.not_lt_of_ge hp hh
    have hM:ell i-1<witnessBase p:=by
      unfold witnessBase
      have hh:=two_gt (ell p+1)
      omega
    simp only [actualPredicate,predicate]
    split
    · unfold powerTag
      rw [if_neg (by omega : ell i-1≠2*witnessBase p)]
      simp [show ¬witnessBase p≤ell i-1 by omega]
    · rfl
#print axioms localPredicate_exact
end ATG.G2620
