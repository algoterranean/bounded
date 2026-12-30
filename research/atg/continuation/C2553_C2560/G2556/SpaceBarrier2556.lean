import Std
namespace ATG.PA2556
universe u

/-- Deterministic internal configurations omit append-only output
contents, because they cannot affect future transition or halting. -/
def orbit {S : Type u} (step : S→S) (start : S) : Nat→S
  | 0 => start
  | n+1 => step (orbit step start n)

theorem orbit_add {S : Type u} (step : S→S) (start : S) (i j : Nat) :
    orbit step start (i+j)=orbit step (orbit step start i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step (orbit step start (i+j))=step (orbit step (orbit step start i) j)
    rw [ih]

/-- A deterministic computation with a first halt at T has pairwise
distinct internal configurations through T. Repeating a configuration
would imply an earlier halt, since output never feeds back. -/
theorem no_repeat_before_first_halt {S : Type u} (step : S→S) (start : S)
    (halt : S→Prop) {T : Nat} (hT : halt (orbit step start T))
    (first : ∀ i<T, ¬halt (orbit step start i))
    {i j : Nat} (hij : i<j) (hj : j≤T) :
    orbit step start i≠orbit step start j := by
  intro he
  have hh := congrArg (fun st => orbit step st (T-j)) he
  change orbit step (orbit step start i) (T-j) = orbit step (orbit step start j) (T-j) at hh
  rw [← orbit_add,← orbit_add] at hh
  have heT : j+(T-j)=T := by omega
  rw [heT] at hh
  have hiT : i+(T-j)<T := by omega
  exact first _ hiT (hh ▸ hT)

/-- Bound a finite first-halting run from an explicit enumeration of
configurations, once the finite pigeonhole property is supplied.
No well-ordering of arbitrary external subsets is assumed. -/
theorem first_halt_config_bound {S : Type u} (step : S→S) (start : S)
    (halt : S→Prop) {T Q : Nat} (hT : halt (orbit step start T))
    (first : ∀ i<T, ¬halt (orbit step start i))
    (cap : ∀ g : Fin (T+1)→S,
      (∀ i j, g i=g j → i=j) → T+1≤Q) :
    T+1≤Q := by
  apply cap (fun i => orbit step start i.val)
  intro i j he
  apply Fin.ext
  by_cases h : i.val=j.val
  · exact h
  · have hi : i.val≤T := by have hh:=i.isLt; omega
    have hj : j.val≤T := by have hh:=j.isLt; omega
    by_cases hij : i.val<j.val
    · exact False.elim (no_repeat_before_first_halt step start halt hT first hij hj he)
    · exact False.elim (no_repeat_before_first_halt step start halt hT first (by omega : j.val<i.val) hi he.symm)

/-- Integral log budget: L=r*floor(log₂ B) ensures 2^L≤B^r. -/
theorem log_budget {B r : Nat} (hB : B≠0) :
    2^(B.log2*r)≤B^r := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le hB) r

/-- Enumerating all advice of length at most L and all configurations
at workspace L costs at most a fixed base polynomial times 2^((C+1)L)
(up to fixed multiplicative overhead absorbed in the base). -/
theorem advice_space_cost {B L r C K : Nat} (hB : B≠0)
    (hL : L≤B.log2*r) :
    B^K * 2^((C+1)*L) ≤ B^(K+r*(C+1)) := by
  have hp : 2^L≤B^r := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) hL) (log_budget hB)
  have hm := Nat.pow_le_pow_left hp (C+1)
  rw [← Nat.pow_mul,← Nat.pow_mul] at hm
  rw [Nat.mul_comm L (C+1)] at hm
  have hh := Nat.mul_le_mul_left (B^K) hm
  rwa [← Nat.pow_add] at hh

/-- Choosing r from the paid degree makes the entire exhaustive
advice/configuration reconstruction fit that degree. -/
theorem budget_fits_degree {B L r C K d : Nat} (hB : B≠0)
    (hL : L≤B.log2*r) (hd : K+r*(C+1)≤d) :
    B^K * 2^((C+1)*L)≤B^d := by
  exact Nat.le_trans (advice_space_cost hB hL)
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hB) hd)

/-- A layer of advice strings of length l, each simulated at a
space cap s, has weighted budget l+C*s. -/
theorem weighted_layer {l s C L : Nat} (h : l+C*s≤L) :
    2^l*(2^s)^C≤2^L := by
  rw [← Nat.pow_mul,← Nat.pow_add,Nat.mul_comm s C]
  exact Nat.pow_le_pow_right (by decide) h

theorem weighted_paid {B l s C r K d : Nat}
    (hB : B≠0) (h : l+C*s≤B.log2*r)
    (hd : K+r≤d) :
    B^K*(2^l*(2^s)^C)≤B^d := by
  have h1 := Nat.le_trans (weighted_layer h) (log_budget hB)
  have h2 := Nat.mul_le_mul_left (B^K) h1
  rw [← Nat.pow_add] at h2
  exact Nat.le_trans h2 (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hB) hd)

#print axioms weighted_layer
#print axioms weighted_paid
#print axioms orbit_add
#print axioms no_repeat_before_first_halt
#print axioms first_halt_config_bound
#print axioms log_budget
#print axioms advice_space_cost
#print axioms budget_fits_degree
end ATG.PA2556
