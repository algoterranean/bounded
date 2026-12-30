import PaperII
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
namespace ATG.Split3143
open ATG.PaperII
def hpoly {K:Type*}[CommRing K](t:K):K := t*t+t+1

/-- Over the literal binary field the selector cannot switch constraints off. -/
theorem binary_selector (t:ZMod 2):hpoly t=1 := by
  fin_cases t <;> decide

def fal (a:Word)(c:List Literal):ZMod 2 :=
  (c.map (fun l=>if litTrue a l then 0 else 1)).prod

theorem fal_zero (a:Word)(c:List Literal):
    fal a c=0 ↔ ∃ l∈c,litTrue a l=true := by
  induction c with
  | nil => simp [fal]
  | cons l c ih =>
    have h:fal a (l::c)=(if litTrue a l then 0 else 1)*fal a c := by
      simp [fal]
    rw [h]
    cases hb:litTrue a l
    · simp [hb,ih]
    · simp [hb]

/-- Actual historical raw CNF valuation, not a substitute SAT predicate. -/
theorem guarded_binary (F:CNF)(a:Word)(t:ZMod 2):
    semanticVerify F a=true ↔
      a.length=formulaWidth F ∧ ∀ c∈F,hpoly t*fal a c=0 := by
  rw [Selector.semantic_iff]
  simp [binary_selector,Selector.bodyTrue,fal_zero]

-- Concrete GF4 bit-pair model alpha^2=alpha+1. Field laws of the
-- irreducible quotient used externally; the actual selector value is exact.
abbrev F4 := ZMod 2 × ZMod 2
def fadd (x y:F4):F4 := (x.1+y.1,x.2+y.2)
def fmul (x y:F4):F4 :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)
def alpha:F4 := (0,1)
def unity:F4 := (1,0)
theorem gf4_selector : fadd (fadd (fmul alpha alpha) alpha) unity=(0,0) := by decide
theorem gf4_alpha_nonbinary : alpha≠(0,0) ∧ alpha≠unity := by decide

theorem gf4_switches_off (p:F4) :
    fmul (fadd (fadd (fmul alpha alpha) alpha) unity) p=(0,0) := by
  rw [gf4_selector]
  simp [fmul]

/-- For any extension field with this root, every guarded polynomial
    vanishes regardless of the chosen original variables. -/
theorem extension_selector {K:Type*}[CommRing K](t p:K)(ht:hpoly t=0):
    hpoly t*p=0 := by rw [ht,zero_mul]

/-- Positive minrank-to-tensor witness identity, independently of the
    field and for any number of derivative and residual rank-one factors. -/
theorem tensor_slice_witness {K:Type*}[CommRing K] {I J X L:Type*}
    [Fintype X] [DecidableEq X] [Fintype L]
    (A:X→I→J→K)(B:L→I→J→K)(C:I→J→K)(σ:X→K)
    (h:∀ i j,C i j=(∑ l,B l i j)-(∑ x,σ x*A x i j))
    (i:I)(j:J)(s:Option X):
    (∑ x,A x i j*(match s with | none=> -σ x | some y=>if x=y then 1 else 0))+
     (∑ l,B l i j*(match s with | none=>1 | some _=>0))
      = (match s with | none=>C i j | some y=>A y i j) := by
  cases s with
  | none =>
    simp [h, mul_comm, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
  | some y => simp [mul_ite]

/-- On a common geometric zero in an extension field, no certificate
    independent of the Boolean equation placeholders can prove contradiction. -/
theorem no_boolean_free {K X Y Z:Type*}[CommRing K][Nontrivial K]
    (C:X→(Y→K)→(Z→K)→K)(p:X→Y→K)(b:X→Z→K)
    (h0:∀x,C x (fun _=>0) (fun _=>0)=0)
    (h1:∀x,C x (p x) (b x)=1)
    (free:∀ x y z z',C x y z=C x y z')
    (w:X)(hw:∀i,p w i=0):False := by
  have he:p w=(fun _=>0):=funext hw
  have hc:=h1 w
  rw [he,free w (fun _=>0) (b w) (fun _=>0),h0 w] at hc
  exact zero_ne_one hc

#print axioms binary_selector
#print axioms fal_zero
#print axioms guarded_binary
#print axioms gf4_selector
#print axioms gf4_alpha_nonbinary
#print axioms gf4_switches_off
#print axioms extension_selector
#print axioms tensor_slice_witness
#print axioms no_boolean_free
end ATG.Split3143
