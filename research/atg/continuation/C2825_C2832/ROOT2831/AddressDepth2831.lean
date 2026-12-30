import Std
namespace AddressDepth2831

def parity : List Bool → Bool
 | [] => false
 | x::xs => Bool.xor x (parity xs)

theorem parity_append (xs ys : List Bool) :
    parity (xs++ys) = Bool.xor (parity xs) (parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih =>
    simp only [List.cons_append,parity,ih]
    cases x <;> cases parity xs <;> cases parity ys <;> rfl

/-- One distinguished free address position can be solved for parity,
leaving all other free positions independently selectable. -/
def parityFill (fixed desired : Bool) (free : List Bool) : List Bool :=
  free ++ [Bool.xor (Bool.xor fixed (parity free)) desired]

theorem fill_sign (fixed desired : Bool) (free : List Bool) :
    Bool.xor fixed (parity (parityFill fixed desired free)) = desired := by
  unfold parityFill
  rw [parity_append]
  simp only [parity]
  cases fixed <;> cases desired <;> cases parity free <;> rfl

theorem fill_preserves_prefix (fixed desired : Bool) (free : List Bool) :
    (parityFill fixed desired free).take free.length = free := by
  simp [parityFill]

theorem fill_injective_on_length (fixed desired : Bool) (u v : List Bool)
    (hlen : u.length = v.length)
    (h : parityFill fixed desired u = parityFill fixed desired v) : u=v := by
  have h' := congrArg (fun w => w.take u.length) h
  change List.take u.length (parityFill fixed desired u) = List.take u.length (parityFill fixed desired v) at h'
  rw [fill_preserves_prefix,hlen,fill_preserves_prefix] at h'
  exact h'

theorem candidate_count_exceeds_deleted (e : Nat) : e < 2^e := by
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ]; omega

/-- All components small would have summed boundary >= n, but only
cut deleted edges contribute, at most twice each. -/
theorem giant_must_exist (n e sumBoundary : Nat)
    (big : 2*e < n) (allSmall : n ≤ sumBoundary) (cutCount : sumBoundary ≤ 2*e) : False := by omega

/-- At most e vertices outside giant since edge expansion >= 1 and all
original edges between giant and complement have been deleted. -/
theorem giant_complement (outside cut e : Nat) (expand : outside ≤ cut) (deleted : cut ≤ e) :
    outside ≤ e := Nat.le_trans expand deleted

/-- Later residual expansion even when original regularity is lost. -/
theorem residual_expansion (s orig res e : Nat) (expand : s ≤ orig)
    (loss : orig ≤ res+e) (connected : 1 ≤ res) : s ≤ (e+1)*res := by
  have he : e≤e*res := by simpa using Nat.mul_le_mul_left e connected
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- Counting lemma used after determining a target leaf's wrong arithmetic
place: its compatible roots cannot all be outside giant. -/
theorem candidate_outside_impossible (e candidates outside : Nat)
    (hc : 2^e ≤ candidates) (ho : outside ≤ e) (allOutside : candidates ≤ outside) : False := by
  have h := candidate_count_exceeds_deleted e
  omega

#print axioms parity_append
#print axioms fill_sign
#print axioms fill_preserves_prefix
#print axioms fill_injective_on_length
#print axioms candidate_count_exceeds_deleted
#print axioms giant_must_exist
#print axioms giant_complement
#print axioms residual_expansion
#print axioms candidate_outside_impossible
end AddressDepth2831
