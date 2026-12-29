import Std
namespace D1994

def pos (cell tape field : Nat) : Nat := 5*cell+1+2*tape+field
def set (A : Nat → Nat) (i v : Nat) : Nat → Nat := fun j => if j=i then v else A j

theorem packed_injective (c d t u f g : Nat)
    (ht : t < 2) (hu : u < 2) (hf : f < 2) (hg : g < 2)
    (h : pos c t f = pos d u g) : c=d ∧ t=u ∧ f=g := by
  unfold pos at h
  have hc : c=d := by omega
  subst d
  have ht' : t=u := by omega
  subst u
  exact ⟨rfl,rfl,by omega⟩

theorem packed_other_unchanged (A : Nat → Nat) (c d t u f g v : Nat)
    (ht : t < 2) (hu : u < 2) (hf : f < 2) (hg : g < 2)
    (hne : c ≠ d ∨ t ≠ u ∨ f ≠ g) :
    set A (pos c t f) v (pos d u g) = A (pos d u g) := by
  have hh : pos d u g ≠ pos c t f := by
    intro h
    obtain ⟨hd,hu',hg'⟩ := packed_injective c d t u f g ht hu hf hg h.symm
    rcases hne with h | h | h
    · exact h hd
    · exact h hu'
    · exact h hg'
  simp [set,hh]

theorem packed_right_offset (c t f : Nat) :
    pos (c+1) t f = pos c t f + 5 := by
  simp [pos,Nat.mul_add];omega

theorem packed_left_offset (c t f : Nat) (hc : 0 < c) :
    pos c t f = pos (c-1) t f + 5 := by
  unfold pos
  omega

theorem paired_right (h : Nat) : 2*(h+1)=2*h+2 := by omega
theorem paired_left (h : Nat) : 2*(h-1)=2*h-2 := by omega

theorem next_block_capacity (head steps : Nat) (h : head ≤ steps) :
    head+1 ≤ steps+1 := Nat.succ_le_succ h

theorem quadratic_bound (a c t cost : Nat)
    (h : cost ≤ a + c*(t+1)*(t+1)) :
    cost ≤ a+c*(t+2)*(t+2) := by
  have hh : (t+1)*(t+1) ≤ (t+2)*(t+2) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc
    cost ≤ a+c*(t+1)*(t+1) := h
    _ = a+c*((t+1)*(t+1)) := by rw [Nat.mul_assoc]
    _ ≤ a+c*((t+2)*(t+2)) := Nat.add_le_add_left (Nat.mul_le_mul_left c hh) a
    _ = a+c*(t+2)*(t+2) := by rw [Nat.mul_assoc]

#print axioms packed_injective
#print axioms packed_other_unchanged
#print axioms packed_right_offset
#print axioms packed_left_offset
#print axioms paired_right
#print axioms paired_left
#print axioms next_block_capacity
#print axioms quadratic_bound
end D1994
