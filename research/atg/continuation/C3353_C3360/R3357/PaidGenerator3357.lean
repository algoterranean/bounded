import Std
namespace PaidGenerator3357

-- Exact quantifier elimination for the bounded positive record check.
-- These two implications must come from actual deterministic receipt
-- construction and completeness, not from a presumed truth oracle.
theorem no_timely_iff {Z : Type} (Timely : Z → Prop)
    (test : Bool) (receipt : Z)
    (hproduce : test=true→Timely receipt)
    (hcomplete : ∀z,Timely z→test=true):
    (∀z,¬Timely z) ↔ test=false := by
  constructor
  · intro h
    cases ht:test with
    | false => rfl
    | true => exact False.elim (h receipt (hproduce ht))
  · intro h z hz
    have he:=hcomplete z hz
    rw [h] at he
    cases he

-- One actual Boolean check is evaluated on each member of the finite
-- Herbrand list. The certificate test and external KPT/Herbrand theorem
-- are not hidden in this finite-selection kernel.
def pick {α : Type} (test : α → Bool) (fallback : α) : List α → α
  | [] => fallback
  | x :: xs => if test x then x else pick test fallback xs

theorem pick_ok {α : Type} (test : α → Bool) (fallback : α) (xs : List α)
    (h : ∃ x, x ∈ xs ∧ test x = true) : test (pick test fallback xs) = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : test x = true
    · simp [pick,hx]
    · have ht : ∃ y,y ∈ xs ∧ test y = true := by
        obtain ⟨y,hy,hy'⟩:=h
        rcases List.mem_cons.mp hy with he|hm
        · subst y; exact False.elim (hx hy')
        · exact ⟨y,hm,hy'⟩
      simp [pick,hx,ih ht]

-- This is exactly the cap-size arithmetic once a physical 2^d word
-- and input length n+2 are both bounded by 2^b.
theorem cap_qp (n d b : Nat) (hn:n+2≤2^b) (hd:d≤b) :
    (n+2)^d ≤ 2^(b*b) := by
  calc
    (n+2)^d ≤ (2^b)^d := Nat.pow_le_pow_left hn d
    _ = 2^(b*d) := (Nat.pow_mul 2 b d).symm
    _ ≤ 2^(b*b) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b hd)

theorem d_le_from_paid (d b : Nat) (h:2^d≤2^b):d≤b := by
  by_cases hn:d≤b
  · exact hn
  · have hd : b<d:=Nat.lt_of_not_ge hn
    exact False.elim ((Nat.not_lt_of_ge h) (Nat.pow_lt_pow_right (by decide) hd))

-- If the fixed teacher ran in exp(C*d^c) and a hardwired replay
-- can solve at that cost (with exterior constants absorbed), the query
-- exponent must stay in the intermediate-size window.
theorem hard_query_log_bound (d b e : Nat)
    (h:(2^b)^d < 2^e) : b*d < e := by
  rw [←Nat.pow_mul] at h
  by_cases hh:b*d<e
  · exact hh
  · have hle:e≤b*d:=Nat.le_of_not_gt hh
    exact False.elim ((Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hle)) h)

-- Exterior finite payment amplification of a single degree. In the
-- model every successive word is existentially supplied by PowTotal(d).
def iterPow (b d:Nat) : Nat→Nat
  | 0=>b
  | r+1=> (iterPow b d r)^d

theorem iterPow_eq (b d r:Nat):iterPow b d r=b^(d^r):=by
  induction r with
  | zero=>simp [iterPow]
  | succ r ih=>rw [iterPow,ih,←Nat.pow_mul, Nat.pow_succ]

theorem exp_payment (d r:Nat):iterPow (2^d) d r=2^(d^(r+1)):=by
  rw [iterPow_eq,←Nat.pow_mul,Nat.pow_succ,Nat.mul_comm]

-- Actual historical variable names have one unary token per name+1.
-- A strictly increasing list of distinct names starting at least b
-- contributes the triangular lower bound in unary name tokens.
def OrderedFrom : Nat → List Nat → Prop
  | _, [] => True
  | b, x::xs => b≤x ∧ OrderedFrom (x+1) xs

def unaryCost : List Nat → Nat
  | [] => 0
  | x::xs => x+1+unaryCost xs

theorem names_cost (xs:List Nat) (b:Nat) (h:OrderedFrom b xs):
    xs.length*(2*b+xs.length+1) ≤ 2*unaryCost xs := by
  induction xs generalizing b with
  | nil => simp [unaryCost]
  | cons x xs ih =>
    obtain ⟨hb,ht⟩:=h
    have he:=ih (x+1) ht
    let m:=xs.length
    have hm:2*b+m+2≤2*x+m+2:=by omega
    have hmon:=Nat.mul_le_mul_left (m+1) hm
    have hsum : (m+1)*(2*x+m+2)=m*(2*(x+1)+m+1)+2*(x+1) := by
      calc
        _ = m*(2*x+m+2)+(2*x+m+2) := by rw [Nat.add_mul,Nat.one_mul]
        _ = m*((2*x+m+2)+1)+2*(x+1) := by
          rw [Nat.mul_add m (2*x+m+2) 1,Nat.mul_one]
          omega
        _ = _ := by rw [show (2*x+m+2)+1=2*(x+1)+m+1 by omega]
    change (m+1)*(2*b+m+2) ≤ 2*(x+1+unaryCost xs)
    change m*(2*(x+1)+m+1)≤2*unaryCost xs at he
    calc
      _ ≤ (m+1)*(2*x+m+2) := hmon
      _ = m*(2*(x+1)+m+1)+2*(x+1) := hsum
      _ ≤ 2*unaryCost xs+2*(x+1) := Nat.add_le_add_right he _
      _ = _ := by omega

theorem raw_distinct_width (xs:List Nat) (n:Nat)
    (hn:OrderedFrom 0 xs) (hpaid:3*unaryCost xs≤n):
    3*xs.length*(xs.length+1) ≤ 2*n := by
  have h:=names_cost xs 0 hn
  simp only [Nat.mul_zero,Nat.zero_add] at h
  have h3:=Nat.mul_le_mul_left 3 h
  rw [←Nat.mul_assoc] at h3
  have hc : 3*(2*unaryCost xs)=2*(3*unaryCost xs):=by omega
  omega

#print axioms no_timely_iff
#print axioms pick_ok
#print axioms cap_qp
#print axioms d_le_from_paid
#print axioms hard_query_log_bound
#print axioms iterPow_eq
#print axioms exp_payment
#print axioms names_cost
#print axioms raw_distinct_width
end PaidGenerator3357
