import Std
namespace R2305

def errBit (x y : Bool) : Int := if x = y then 0 else 1
def bit (x : Bool) : Int := if x then 1 else 0

theorem errBit_factor (x y : Bool) :
  errBit x y = bit x + bit y - 2 * bit x * bit y := by
  cases x <;> cases y <;> decide

def errors : List (Bool × Bool) → Int
  | [] => 0
  | (x,y)::xs => errBit x y + errors xs
def xbits : List (Bool × Bool) → Int
  | [] => 0
  | (x,_)::xs => bit x + xbits xs
def ybits : List (Bool × Bool) → Int
  | [] => 0
  | (_,y)::xs => bit y + ybits xs
def dotbits : List (Bool × Bool) → Int
  | [] => 0
  | (x,y)::xs => bit x * bit y + dotbits xs

theorem errors_factor (xs : List (Bool × Bool)) :
    errors xs = xbits xs + ybits xs - 2 * dotbits xs := by
  induction xs with
  | nil => rfl
  | cons xy xs ih =>
    rcases xy with ⟨x,y⟩
    simp only [errors, xbits, ybits, dotbits, errBit_factor, ih, Int.mul_add]
    cases x <;> cases y <;> simp [bit] <;> omega

theorem gap_near_zero (a b : Int) (hzero : a = 0) (hn : b < 1)
  (hnonneg : 0 ≤ b) : a = b := by omega

theorem close_rep_good {W : Type} (c : W → Int) (Good : W → Prop)
    (a b d : Int) (gap : a + d < b)
    (bad : ∀ w, ¬ Good w → b ≤ c w)
    (w w' : W) (hw : c w ≤ a) (close : c w' ≤ c w + d) :
    Good w' := by
  classical
  by_cases h : Good w'
  · exact h
  · have hh := bad w' h
    omega

theorem distinct_key_miss {F W : Type} (Val : F → W → Prop)
    (key : Nat → F) (w : Nat → W)
    (valid : ∀ i, Val (key i) (w i))
    (a : List W) (i : Nat)
    (miss : ∀ v, v ∈ a → ¬ Val (key i) v) :
    Val (key i) (w i) ∧ w i ∉ a :=
  ⟨valid i, fun h => miss (w i) h (valid i)⟩

theorem triangular_sep {I : Type} (c : I → I → Int)
    (i j : I) (hit : c i i = 0) (miss : 0 < c i j) :
    (fun k => c k i) ≠ (fun k => c k j) := by
  intro h
  have z := congrFun h i
  omega

theorem finite_width_cost (r c b M : Nat) (h : c ≤ r) (fit : r*(2*b+2) ≤ M) :
 c*(2*b+2) ≤ M := Nat.le_trans (Nat.mul_le_mul_right _ h) fit

theorem positive_literal_expand (x : Bool) (p : Int) :
    (if x then 0 else p) = p - bit x*p := by
  cases x <;> simp [bit]

theorem negative_literal_expand (x : Bool) (p : Int) :
    (if x then p else 0) = bit x*p := by
  cases x <;> simp [bit]

#print axioms positive_literal_expand
#print axioms negative_literal_expand
#print axioms errBit_factor
#print axioms errors_factor
#print axioms gap_near_zero
#print axioms close_rep_good
#print axioms distinct_key_miss
#print axioms triangular_sep
#print axioms finite_width_cost
end R2305
