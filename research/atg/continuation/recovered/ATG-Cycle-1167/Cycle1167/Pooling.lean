import Std
set_option autoImplicit false
namespace Cycle1167

-- Each slot stores one short-prefix descriptor with a local clock bound.
theorem slot_budget (m c : Nat) :
    (m+1) * (m+1)^c = (m+1)^(c+1) := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem pooled_clock (n t a r : Nat) (h : t ≤ (n+2)^a) :
    t^r ≤ (n+2)^(a*r) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left h r

theorem pooled_read_cost (n t a c : Nat) (h : t ≤ (n+2)^a) :
    t^c ≤ (n+2)^(a*c) := pooled_clock n t a c h

-- The selected descriptor's correctness on its prefix is all that is needed.
theorem pooled_correct (D SAT : Nat → Bool)
    (run : Nat → Nat → Bool) (choose : Nat → Nat)
    (lo hi : Nat)
    (covered : ∀ n, lo ≤ n → n ≤ hi → n ≤ choose n)
    (correct : ∀ n, lo ≤ n → n ≤ hi →
      ∀ x, x ≤ choose n → run (choose n) x = SAT x)
    (out : ∀ n, D n = run (choose n) n)
    (n : Nat) (hlo : lo ≤ n) (hhi : n ≤ hi) : D n = SAT n := by
  rw [out]
  exact correct n hlo hhi n (covered n hlo hhi)

-- Abstract action summary: ordered action composition, not commutation.
def applyActions {α : Type} (xs : List (α → α)) (v : α) : α :=
  xs.foldl (fun x f => f x) v

def summary {α : Type} (xs : List (α → α)) : α → α :=
  xs.foldl (fun g f => f ∘ g) id

theorem summary_correct {α : Type} (xs : List (α → α)) (v : α) :
    summary xs v = applyActions xs v := by
  have aux : ∀ (ys : List (α → α)) (g : α → α),
      (ys.foldl (fun g f => f ∘ g) g) v = applyActions ys (g v) := by
    intro ys
    induction ys with
    | nil => intro g; rfl
    | cons f fs ih => intro g; exact ih (f ∘ g)
  exact aux xs id

theorem summary_append {α : Type} (xs ys : List (α → α)) (v : α) :
    summary (xs ++ ys) v = summary ys (summary xs v) := by
  simp [summary_correct, applyActions, List.foldl_append]

-- One fixed stored macro per control state suffices; the semantic order matters.
theorem macro_simulation {α : Type} (segment : Nat → List (α → α))
    (state : Nat) (v : α) :
    summary (segment state) v = applyActions (segment state) v :=
  summary_correct (segment state) v

def repeatAct {α : Type} (f : α → α) (k : Nat) (x : α) : α :=
  match k with
  | 0 => x
  | k+1 => f (repeatAct f k x)

theorem repeat_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    repeatAct f (a+b) x = repeatAct f b (repeatAct f a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, repeatAct, ih, repeatAct]

theorem repeat_double {α : Type} (f : α → α) (a : Nat) (x : α) :
    repeatAct f (a+a) x = repeatAct f a (repeatAct f a x) :=
  repeat_add f a a x

-- Rescaling m to m^a preserves description length and normalizes the clock.
theorem rescale_input (m a j ell : Nat) (h : a*j ≤ ell) (hm : 1 ≤ m) :
    (m^a)^j ≤ m^ell := by
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right hm h

theorem rescale_clock (m a j C H ell r : Nat)
    (hm : 1 ≤ m) (h1 : ell ≤ H*(a*j)) (h2 : r ≤ C*ell) :
    m^r ≤ (m^a)^(C*H*j) := by
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right hm
  calc
    r ≤ C*ell := h2
    _ ≤ C*(H*(a*j)) := Nat.mul_le_mul_left C h1
    _ = a*(C*H*j) := by ac_rfl

#print axioms rescale_input
#print axioms rescale_clock
#print axioms repeat_add
#print axioms repeat_double
#print axioms slot_budget
#print axioms pooled_clock
#print axioms pooled_read_cost
#print axioms pooled_correct
#print axioms summary_correct
#print axioms summary_append
#print axioms macro_simulation
end Cycle1167
