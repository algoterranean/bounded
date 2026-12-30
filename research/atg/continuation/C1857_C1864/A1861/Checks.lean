import Std
namespace A1861
theorem margin_count (h n L Y : Nat) (hy : Y ≤ 2^h) (hm : h+n ≤ L) :
    Y * 2^n ≤ 2^L := by
  calc
    Y * 2^n ≤ 2^h * 2^n := Nat.mul_le_mul_right _ hy
    _ = 2^(h+n) := (Nat.pow_add ..).symm
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hm

theorem deterministic_output_count {W R : Type} (f : W → R) (ys : List W)
    (h : Nat) (hy : ys.length ≤ 2^h) : (ys.map f).length ≤ 2^h := by
  simpa using hy

theorem issued_earlier (i j : Nat) (issued : Prop)
    (hi : issued) (noFuture : issued → ¬ i ≤ j) : j < i :=
  Nat.lt_of_not_ge (noFuture hi)

theorem chronology_nodup (l : List Nat)
    (h : l.Pairwise (fun i j => j < i)) : l.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.Pairwise.imp _ h
  intro a b hlt heq
  subst b
  exact Nat.lt_irrefl _ hlt

theorem reflected_failure {F W C : Type} (G : F) (Valid : F → W → Prop)
    (Accepted : C → Prop) (safe : ∀ c, Accepted c → ∀ w, ¬ Valid G w)
    (c : C) (a : Accepted c) (w : W) : ¬ Valid G w :=
  safe c a w

theorem checked_replacement {W V : Type} (F : W → Prop) (G : V → Prop)
    (project : W → V) (correct : ∀ w, F w → G (project w))
    (negative : ∀ v, ¬ G v) : ∀ w, ¬ F w := by
  intro w hw
  exact negative (project w) (correct w hw)

#print axioms margin_count
#print axioms deterministic_output_count
#print axioms issued_earlier
#print axioms chronology_nodup
#print axioms reflected_failure
#print axioms checked_replacement
end A1861
