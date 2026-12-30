import Mathlib.Tactic.Ring
namespace A2942
/-- One uniform internal degree handles every query; no dependence on
nominal horizon or actual supplied elapsed. K is a fixed physical simulator
constant (or padded to a fixed power of two). -/
theorem quadratic_clock (n t d k : Nat) (hd : 0<d) (ht : t≤(n+2)^d) :
    2^k*(n+t+2)^2≤(n+2)^(2*d+k+2) := by
  have hbase : n+2≤(n+2)^d := Nat.le_self_pow (by omega) _
  have hsum : n+t+2≤2*(n+2)^d := by omega
  have hsq : (n+t+2)^2≤(2*(n+2)^d)^2 := Nat.pow_le_pow_left hsum 2
  calc
    _ ≤ 2^k*(2*(n+2)^d)^2 := Nat.mul_le_mul_left _ hsq
    _ = 2^(k+2)*(n+2)^(2*d) := by
      rw [mul_pow,←pow_mul,←Nat.mul_assoc,←pow_add,Nat.mul_comm d 2]
    _ ≤ (n+2)^(k+2)*(n+2)^(2*d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [←pow_add]; congr 1 <;> omega

def GlobalD {E U X W Z : Type} (legal : E→U→Prop)
    (guard : X→W→Prop) (Q : E→U→X→W→Z→Prop) :=
  ∃ e u,legal e u ∧ ∀ x w,guard x w→∃ z,Q e u x w z

/-- Logical transport kernel for actual ordinary source and target. The
functions are explicit hypotheses here; this lemma is not a proof of
correctness of arbitrary compiler implementations. -/
theorem global_transport {E U E' U' X W Z Z' : Type}
    (L:E→U→Prop) (L':E'→U'→Prop) (G:X→W→Prop)
    (Q:E→U→X→W→Z→Prop) (Q':E'→U'→X→W→Z'→Prop)
    (comp:E→E') (deg:E→U→U') (reply:E→U→X→W→Z→Z')
    (hl:∀ e u,L e u→L' (comp e) (deg e u))
    (hq:∀ e u x w z,L e u→G x w→Q e u x w z→
      Q' (comp e) (deg e u) x w (reply e u x w z)) :
    GlobalD L G Q → GlobalD L' G Q' := by
  rintro ⟨e,u,he,h⟩
  refine ⟨comp e,deg e u,hl e u he,?_⟩
  intro x w hg
  obtain ⟨z,hz⟩:=h x w hg
  exact ⟨reply e u x w z,hq e u x w z he hg hz⟩

#print axioms quadratic_clock
#print axioms global_transport
end A2942
