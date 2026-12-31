import Std
namespace Chronology3389

/-- Total carry lengths before overflow. In the binary counter, doubling
the width creates two previous blocks separated by the all-ones lower block. -/
def carries : Nat → Nat
  | 0 => 0
  | m+1 => 2 * carries m + m

theorem carries_exact (m : Nat) : carries m + m + 1 = 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [carries, Nat.pow_succ]
    omega

/-- Init 2m+1, two overhead steps per nonoverflow increment, two
steps per carried one, final m+1 steps. -/
def totalElapsed (m : Nat) :=
  (2*m+1) + 2*(2^m-1) + 2*carries m + (m+1)

theorem elapsed_exact (m : Nat) : totalElapsed m + 2 = 4 * 2^m + m := by
  have h := carries_exact m
  unfold totalElapsed
  omega

theorem exponential_payment (m : Nat) : 2^m ≤ totalElapsed m := by
  have h := elapsed_exact m
  omega

theorem unique_interval {A : Nat → Nat} (hA : ∀ n, A n < A (n+1))
    {i j t : Nat} (hi : A i ≤ t ∧ t < A (i+1))
    (hj : A j ≤ t ∧ t < A (j+1)) : i=j := by
  have mono : ∀ a k, A a ≤ A (a+k) := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (hA (a+k)))
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro h
    have hz : i = j+1+(i-j-1) := by omega
    have hb := mono (j+1) (i-j-1)
    rw [← hz] at hb
    omega
  · apply Classical.byContradiction
    intro h
    have hz : j = i+1+(j-i-1) := by omega
    have hb := mono (i+1) (j-i-1)
    rw [← hz] at hb
    omega

/-- A concrete NO receipt is a legal teacher answer for every invalid
challenge on the same raw formula. Hence a winning repeat must supply Val. -/
theorem forced_repeat {W Z : Type} {Val : W → Prop} {Q : W → Z → Prop}
    (z : Z) (no : ∀ w, ¬Val w → Q w z)
    {w : W} (win : ∀ r, ¬Q w r) : Val w := by
  apply Classical.byContradiction
  intro h
  exact win z (no w h)

/-- Once actual Cook inverse Val is established, winning the restricted
repeat game yields an inverse, regardless of how a short-view source
computed its challenge. -/
theorem repeat_inverts {W Z X Y : Type} {Val : W → Prop} {Q : W → Z → Prop}
    (z : Z) (no : ∀ w, ¬Val w → Q w z)
    (f : X → Y) (project : W → X) (y : Y)
    (lift : ∀ w, Val w → f (project w)=y)
    {w : W} (win : ∀ r, ¬Q w r) : f (project w)=y :=
  lift w (forced_repeat z no win)

#print axioms carries_exact
#print axioms elapsed_exact
#print axioms exponential_payment
#print axioms unique_interval
#print axioms forced_repeat
#print axioms repeat_inverts
end Chronology3389
