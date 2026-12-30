import Std
namespace R2321

theorem covered_forecast {W : Type} (Val : W → Prop)
    (seeds : List W) (w : W) (hw : Val w) (hmem : w ∈ seeds) :
    ∃ v, v ∈ seeds ∧ Val v := ⟨w,hmem,hw⟩

theorem sound_sparse_forecast {S W R : Type} [Zero R]
    (decode : S → W) (Val : W → Prop) (g : S → R)
    (sparse : S → Prop) (sound : ∀ s, g s ≠ 0 → Val (decode s))
    (hit : ∃ s, sparse s ∧ g s ≠ 0) :
    ∃ s, sparse s ∧ Val (decode s) := by
  obtain ⟨s,hs,hg⟩ := hit
  exact ⟨s,hs,sound s hg⟩

def mon (x : Nat → Int) : List Nat → Int
  | [] => 1
  | i::xs => x i * mon x xs

def masked (x : Nat → Int) (S : List Nat) (i : Nat) : Int :=
  if i ∈ S then x i else 0

theorem mon_mask_inside (x : Nat → Int) (is S : List Nat)
    (inside : ∀ j, j ∈ is → j ∈ S) :
    mon (masked x S) is = mon x is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hi := inside i List.mem_cons_self
    have ht := ih (fun j hj => inside j (List.mem_cons_of_mem i hj))
    simp [mon, masked, hi, ht]

theorem mon_mask_outside (x : Nat → Int) (is S : List Nat)
    (j : Nat) (hj : j ∈ is) (out : j ∉ S) :
    mon (masked x S) is = 0 := by
  induction is with
  | nil => simp at hj
  | cons i is ih =>
    rcases List.mem_cons.mp hj with he | ht
    · subst i
      simp [mon,masked,out]
    · simp [mon, ih ht]

theorem two_coordinate_mobius (a b c d : Int) :
  (a+b+c+d) - (a+b) - (a+c) + a = d := by omega

theorem singleton_mobius (a b : Int) : (a+b)-a=b := by omega

theorem zero_subtract (a b : Int) (ha : a=0) (hb : b=0) :
    a-b=0 := by omega

def four (l u v : Bool) : Bool :=
  (l || u || v) &&
  (l || u || !v) &&
  (l || !u || v) &&
  (l || !u || !v)

theorem four_forces (l u v : Bool) : four l u v = l := by
  cases l <;> cases u <;> cases v <;> decide

def lit (x s : Bool) : Bool := x == s
theorem unique_false_aux (u v a b : Bool) :
    (!(lit u a || lit v b)) = (lit (!u) a && lit (!v) b) := by
  cases u <;> cases v <;> cases a <;> cases b <;> decide

theorem first_yes_stable {W : Type} (Val : W → Prop) (first : W)
    (good : Val first) (late : W) :
    (if True then Val first else ¬ Val late) := by simp [good]

theorem range_cost (r d M : Nat) (hr : r ≤ M) :
    r*d ≤ M*d := Nat.mul_le_mul_right _ hr

#print axioms covered_forecast
#print axioms sound_sparse_forecast
#print axioms mon_mask_inside
#print axioms mon_mask_outside
#print axioms two_coordinate_mobius
#print axioms singleton_mobius
#print axioms zero_subtract
#print axioms four_forces
#print axioms unique_false_aux
#print axioms first_yes_stable
#print axioms range_cost
end R2321
