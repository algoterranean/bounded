import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Root3367
def prefixLen (n w : Nat) : Nat := n+3*w*(w+4)

/-- The exact historical unit-child length bound, conservative common exponent. -/
theorem literal_child_bound {n w:Nat}(hw:w≤n) :
    prefixLen n w≤(n+2)^4 := by
  have h : w*(w+4)≤n*(n+4):=Nat.mul_le_mul hw (by omega)
  have h' : n+3*w*(w+4)≤n+3*n*(n+4):=by nlinarith only [h]
  unfold prefixLen
  have he:(n+2)^4 = (n+3*n*(n+4))+(n^4+8*n^3+21*n^2+19*n+16) := by ring
  rw [he]
  omega

theorem literal_child_pow {n w:Nat}(hn:2≤n)(hw:w≤n) :
    prefixLen n w≤n^8 := by
  have h:=literal_child_bound hw
  have h1:n+2≤n^2:=by nlinarith
  have h2:(n+2)^4≤(n^2)^4:=Nat.pow_le_pow_left h1 4
  rw [←Nat.pow_mul] at h2
  exact Nat.le_trans h (by simpa using h2)

theorem robust_child_window {a K n w:Nat}
    (ha:2≤a)(hn:a≤n)(hupper:n≤a^K)(hw:w≤n) :
    a≤prefixLen n w ∧ prefixLen n w≤a^(K*8) := by
  constructor
  · unfold prefixLen;omega
  · have h:=literal_child_pow (by omega :2≤n) hw
    have h2:n^8≤(a^K)^8:=Nat.pow_le_pow_left hupper 8
    rw [←Nat.pow_mul] at h2
    exact Nat.le_trans h h2

/-- Abstract robust-window contradiction at an actual FP output-length bound. -/
def RobustGood (Fast:Nat→Prop) : Prop :=
  ∀ K N:Nat,∃ a,2≤a ∧ N≤a ∧ ∀ n,a≤n→n≤a^K→Fast n

def CofinalBad (Fast:Nat→Prop) (out:Nat→Nat) : Prop :=
  ∀ a,a≤out a ∧ ¬ (Fast (out a))

theorem robust_blocks_selector {Fast:Nat→Prop}(h:RobustGood Fast)
    (out:Nat→Nat)(K N:Nat)(hsize:∀ a, N≤a → out a≤a^K) :
    ¬CofinalBad Fast out := by
  intro bad
  obtain ⟨a,ha,hN,hfast⟩:=h K N
  exact (bad a).2 (hfast (out a) (bad a).1 (hsize a hN))

/-- If every output length lies in a polynomial stretch, no selector whose
    outputs are all genuine hard positives can cross robust easy windows.
    Formulated for actual input records, not only numerical Fast. -/
theorem robust_blocks_witness_selector
    {F W:Type} (length:F→Nat)(Valid:F→W→Prop)(Timely:F→Prop)
    (h:∀ K N:Nat,∃a,2≤a ∧ N≤a ∧ ∀f:F,a≤length f→length f≤a^K→(∀w,Valid f w→Timely f))
    (out:Nat→F×W)(K N:Nat)(hsize:∀ a, N≤a → length (out a).1≤a^K) :
    ¬(∀a,a≤length (out a).1 ∧ Valid (out a).1 (out a).2 ∧ ¬ (Timely (out a).1)) := by
  intro bad
  obtain ⟨a,ha,hN,hfast⟩:=h K N
  obtain ⟨hl,hv,ht⟩:=bad a
  exact ht (hfast (out a).1 hl (hsize a hN) (out a).2 hv)

#print axioms literal_child_bound
#print axioms literal_child_pow
#print axioms robust_child_window
#print axioms robust_blocks_selector
#print axioms robust_blocks_witness_selector
end Root3367
