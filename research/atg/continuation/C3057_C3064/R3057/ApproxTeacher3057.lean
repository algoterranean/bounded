import Std
namespace R3057
variable {Q R : Type}
def complete (p : Q → Option R) (honest : Q → R) (q : Q) : R :=
  (p q).getD (honest q)

theorem complete_correct (good : Q → R → Prop) (p : Q → Option R)
    (honest : Q → R) (hh : ∀ q, good q (honest q))
    (hp : ∀ q r, p q = some r → good q r) :
    ∀ q, good q (complete p honest q) := by
  intro q
  unfold complete
  cases he : p q with
  | none => simpa [he] using hh q
  | some r => simpa [he] using hp q r he

theorem complete_agrees (p : Q → Option R) (honest : Q → R)
    {q : Q} {r : R} (h : p q = some r) :
    complete p honest q = r := by simp [complete,h]

variable {Y : Type}
def Correct (wit ident : Y → Prop) (y : Y) := wit y ∨ ident y
theorem sat_output_is_witness (wit ident : Y → Prop) (h : ∀ y, ¬ ident y)
    {y : Y} (hc : Correct wit ident y) : wit y := by
  rcases hc with hw | hi
  · exact hw
  · exact False.elim (h y hi)

theorem unsat_no_false_yes (wit : Y → Prop) (hn : ∀ y, ¬ wit y)
    (alg : Option Y) : ¬ ∃ y, alg = some y ∧ wit y := by
  rintro ⟨y,_,hy⟩
  exact hn y hy

-- Finite additive bound on the number of first-error tapes in disjoint
-- query slots after imposing a common denominator for conditional bounds.
def totalRisk : List Nat → Nat
  | [] => 0
  | x::xs => x + totalRisk xs

theorem add_risk_bound (xs : List Nat) (b : Nat)
    (h : ∀ a ∈ xs, a ≤ b) : totalRisk xs ≤ xs.length*b := by
  induction xs with
  | nil => simp [totalRisk]
  | cons a as ih =>
    have ha := h a (by simp)
    have hs : ∀ x ∈ as, x ≤ b := fun x hx => h x (by simp [hx])
    simp only [totalRisk,List.length_cons,Nat.add_mul,Nat.one_mul]
    have h0 := ih hs
    omega

#print axioms complete_correct
#print axioms complete_agrees
#print axioms sat_output_is_witness
#print axioms unsat_no_false_yes
#print axioms add_risk_bound
end R3057
