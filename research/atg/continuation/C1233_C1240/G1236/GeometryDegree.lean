import Std
set_option autoImplicit false
namespace GeometryDegree1236

theorem compressed_budget {a b r m u c : Nat}
    (hm : r ≤ m)
    (h : (2*b+a)*u + a*(m-r) + b*c ≤ b*r) :
    (2*b+a)*u+(b+a)*(m-r)+b*c ≤ b*m := by
  have he : m = r + (m-r) := by omega
  have hrhs : b*m = b*r + b*(m-r) := by
    calc
      b*m = b*(r+(m-r)) := congrArg (fun x => b*x) he
      _ = b*r+b*(m-r) := Nat.mul_add b r (m-r)
  rw [hrhs, Nat.add_mul b a (m-r)]
  omega

def pairedXor : List (Bool × Bool) → Bool
  | [] => false
  | (x,y)::xs => Bool.xor (Bool.xor x y) (pairedXor xs)

theorem pairedXor_zero (xs : List (Bool × Bool))
    (h : ∀ p ∈ xs, p.1 = p.2) : pairedXor xs = false := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps : ∀ q ∈ ps, q.1 = q.2 := by intro q hq; exact h q (by simp [hq])
    cases p with
    | mk x y =>
      simp at hp
      simp [pairedXor, hp, ih hps]

theorem omitted_coordinate (f : Nat → Bool) (other : List Nat) :
    pairedXor (other.map (fun i => (f i, f i))) = false := by
  apply pairedXor_zero
  intro p hp
  rcases List.mem_map.mp hp with ⟨i,_,rfl⟩
  rfl

theorem quadratic_step {N u t : Nat} (h : (u+1)*t < N) : N-t > u*t := by
  rw [Nat.add_mul] at h
  omega

theorem mixed_zero_implies_affine {a b c d : Bool}
    (h : Bool.xor (Bool.xor a b) (Bool.xor c d) = false) :
    d = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem pullback_match {A C S : Type} (h : A → C) (Q : C → S)
    (z : A → S) (z' : C → S) (Chart : A → Prop)
    (pull : ∀ a, Chart a → z' (h a) = z a)
    (hit : ∃ a, Chart a ∧ Q (h a) = z' (h a)) :
    ∃ a, Chart a ∧ Q (h a) = z a := by
  rcases hit with ⟨a,ha,hQ⟩
  exact ⟨a,ha,hQ.trans (pull a ha)⟩

#print axioms compressed_budget
#print axioms pairedXor_zero
#print axioms omitted_coordinate
#print axioms quadratic_step
#print axioms mixed_zero_implies_affine
#print axioms pullback_match
end GeometryDegree1236
