import Std
namespace R2017

theorem coveredTruth {F : Type} (R : F → Prop) (correct : F → Prop)
    (tbl : ∀ f, R f → correct f)
    (raw : F) (chart : R raw) : correct raw := tbl raw chart

theorem repeatPolarity {F : Type} (v : F → Bool) (x y : F) (h : x=y) :
    v x = v y := by rw [h]

theorem truthfulNo {F W : Type} (val : F → W → Prop)
    (no : F → Bool) (safe : ∀ f, no f=true → ∀ w, ¬val f w)
    (f : F) (w : W) (hn : no f=true) : ¬val f w := safe f hn w

theorem fanout (n m a b : Nat) (hn : n ≤ a) (hm : m ≤ b) :
    n*m ≤ a*b := Nat.mul_le_mul hn hm

theorem paddedClock (t d base : Nat) (h : t ≤ 2^d) (hb : 2≤base) :
    t≤base^d := Nat.le_trans h (Nat.pow_le_pow_left hb d)

theorem liftProjection {F D W B : Type} (lift : F → D → W → B)
    (valid : B → Prop) (project : B → W)
    (hard : D → W → Prop)
    (proj : ∀ d b, valid b → hard d (project b))
    (f : F) (d : D) (w : W) (h : valid (lift f d w)) :
    hard d (project (lift f d w)) := proj d (lift f d w) h

theorem dangerousNo {F W : Type} (val : F → W → Prop) (roster : F → Prop)
    (yes : F → Prop) (f : F) (w : W)
    (danger : val f w → roster f)
    (truthTable : roster f → val f w → yes f)
    (reportedNo : ¬yes f) : ¬val f w := by
  intro hv
  exact reportedNo (truthTable (danger hv) hv)

theorem newUpgrade {F W : Type} (stored : F → Prop) (sat : F → W → Prop)
    (reportedNo : F → Prop)
    (tableYes : ∀ f, stored f → ¬reportedNo f)
    (f : F) (w : W) (hn : reportedNo f) (_hv : sat f w) : ¬stored f :=
  fun hs => tableYes f hs hn

#print axioms newUpgrade
#print axioms dangerousNo
#print axioms coveredTruth
#print axioms repeatPolarity
#print axioms truthfulNo
#print axioms fanout
#print axioms paddedClock
#print axioms liftProjection
end R2017
