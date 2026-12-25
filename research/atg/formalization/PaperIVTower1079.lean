import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ATG.PaperIVTower1079
/-! Exact integer optimum for the *specified complete coefficient-degree-list*
tower syntax of PI977. The blocks have sizes b_i and stages cost d^b_i.
No claim about arbitrary symbolic syntax or field-operation complexity. -/

def towerCost (d : ℕ) (blocks : List ℕ) : ℕ :=
  (blocks.map fun b => d^b).sum

def increment (d k : ℕ) : ℕ := d^k * (d-1)

theorem pow_step {d k : ℕ} (hd : 1 ≤ d) :
    d^(k+1) = d^k + increment d k := by
  rw [pow_succ,increment]
  calc
    d^k*d = d^k*(1+(d-1)) := by congr 1; omega
    _ = d^k + d^k*(d-1) := by rw [Nat.mul_add,Nat.mul_one]

theorem inc_mono {d a b : ℕ} (hd : 1 ≤ d) (hab : a ≤ b) :
    increment d a ≤ increment d b :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd hab)

theorem power_lower_steps {d q : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    d^q + t * increment d q ≤ d^(q+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    change d^q + (t+1) * increment d q ≤ d^(q+t+1)
    rw [pow_step hd,Nat.add_mul,Nat.one_mul]
    have hh := inc_mono hd (Nat.le_add_right q t)
    omega

theorem power_upper_steps {d b cap : ℕ} (hd : 1 ≤ d) (t : ℕ) (hcap : b+t ≤ cap) :
    d^(b+t) ≤ d^b + t * increment d cap := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ,pow_step hd,Nat.succ_mul]
    have hh := inc_mono hd (show b+t ≤ cap by omega)
    have h := ih (by omega)
    omega

/-- A discrete supporting line of the convex sequence 1,d,d²,.... -/
theorem convex_support {d : ℕ} (hd : 1 ≤ d) (q b : ℕ) :
    d^q + b * increment d q ≤ d^b + q * increment d q := by
  rcases Nat.le_total q b with h | h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    have hh := power_lower_steps (d:=d) (q:=q) hd t
    rw [Nat.add_mul]
    omega
  · have hh := power_upper_steps (d:=d) (b:=b) (cap:=q) hd (q-b) (by omega)
    have he : b+(q-b)=q := by omega
    rw [he] at hh
    have he' : (q-b)*increment d q + b*increment d q = q*increment d q := by
      rw [←Nat.add_mul]
      congr 1
      omega
    omega

theorem sum_support {d : ℕ} (hd : 1 ≤ d) (q : ℕ) (bs : List ℕ) :
    bs.length*d^q + bs.sum*increment d q ≤ towerCost d bs + (bs.length*q)*increment d q := by
  induction bs with
  | nil => simp [towerCost]
  | cons b bs ih =>
    have hb := convex_support hd q b
    simp only [List.length_cons,List.sum_cons,towerCost,List.map_cons] at ih ⊢
    simp only [Nat.succ_mul,Nat.add_mul]
    omega

theorem exact_lower {d : ℕ} (hd : 1 ≤ d) (bs : List ℕ) (h : 0 < bs.length) :
    (bs.length - bs.sum % bs.length) * d^(bs.sum / bs.length) +
      (bs.sum % bs.length) * d^(bs.sum / bs.length + 1) ≤ towerCost d bs := by
  let q := bs.sum / bs.length
  let r := bs.sum % bs.length
  have hq : bs.length*q + r = bs.sum := by
    exact Nat.div_add_mod _ _
  have hr : r < bs.length := Nat.mod_lt _ h
  have hs := sum_support hd q bs
  change (bs.length-r)*d^q + r*d^(q+1) ≤ _
  rw [pow_step hd,Nat.mul_add]
  have he1 : (bs.length-r)*d^q + r*d^q = bs.length*d^q := by
    rw [←Nat.add_mul]
    congr 1
    omega
  have he2 : bs.sum*increment d q = (bs.length*q)*increment d q + r*increment d q := by
    rw [←Nat.add_mul,hq]
  omega

def balancedBlocks (N h : ℕ) : List ℕ :=
  List.replicate (N % h) (N/h+1) ++ List.replicate (h - N%h) (N/h)

theorem balanced_length (N h : ℕ) (hh : 0<h) : (balancedBlocks N h).length = h := by
  have hr := Nat.mod_lt N hh
  simp [balancedBlocks]
  omega

theorem balanced_sum (N h : ℕ) (hh : 0<h) : (balancedBlocks N h).sum = N := by
  have hr := Nat.mod_lt N hh
  have hd := Nat.div_add_mod N h
  simp only [balancedBlocks,List.sum_append,List.sum_replicate,nsmul_eq_mul]
  rw [Nat.mul_add,Nat.mul_one]
  change (N%h)*(N/h)+(N%h)+(h-N%h)*(N/h)=N
  have he : N%h * (N/h) + (h-N%h)*(N/h)=h*(N/h) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

theorem balanced_positive (N h : ℕ) (hh : 0<h) (hle : h ≤ N) :
    ∀ b ∈ balancedBlocks N h, 0 < b := by
  intro b hb
  have q : 0<N/h := Nat.div_pos hle hh
  simp [balancedBlocks,List.mem_replicate] at hb
  rcases hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega

theorem balanced_cost (d N h : ℕ) :
    towerCost d (balancedBlocks N h) =
      (h-N%h)*d^(N/h) + (N%h)*d^(N/h+1) := by
  simp [towerCost,balancedBlocks,List.map_replicate,nsmul_eq_mul,add_comm]

/-- Exact discrete optimum: the balanced integer-block representation
minimizes the sum of all explicitly recorded stage degree-list lengths. -/
theorem balanced_optimum (d N h : ℕ) (hd : 1 ≤ d) (hh : 0<h)
    (bs : List ℕ) (hl : bs.length = h) (hs : bs.sum = N) :
    towerCost d (balancedBlocks N h) ≤ towerCost d bs := by
  have h := exact_lower hd bs (by omega)
  rw [hl,hs] at h
  rw [balanced_cost]
  exact h

#print axioms pow_step
#print axioms inc_mono
#print axioms power_lower_steps
#print axioms power_upper_steps
#print axioms convex_support
#print axioms sum_support
#print axioms exact_lower
#print axioms balanced_length
#print axioms balanced_sum
#print axioms balanced_positive
#print axioms balanced_cost
#print axioms balanced_optimum
end ATG.PaperIVTower1079
