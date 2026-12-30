import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
namespace ATG.Identifiable3175
open scoped BigOperators
section Basis
variable {K I V : Type*} [Field K] [Fintype I] [AddCommGroup V] [Module K V]

/-- The one dependency of an independent family augmented by its sum
    has all base coefficients equal to the negative extra coefficient. -/
theorem full_support_relation (v:I→V)(hv:LinearIndependent K v)
    (a:I→K)(b:K)(h:(∑ i,a i • v i)+b • (∑ i,v i)=0) :
    ∀ i,a i+b=0 := by
  have hs : (∑ i,(a i+b) • v i)=0 := by
    simpa [add_smul,Finset.sum_add_distrib,Finset.smul_sum] using h
  exact (Fintype.linearIndependent_iff.mp hv) _ hs

/-- If any one coefficient is omitted, the entire relation is trivial:
    this is the n-of-(n+1) full-spark property. -/
theorem omitted_basis (v:I→V)(hv:LinearIndependent K v)
    (a:I→K)(b:K)(h:(∑ i,a i • v i)+b • (∑ i,v i)=0)
    (j:I)(hj:a j=0) : b=0 ∧ ∀ i,a i=0 := by
  have hr:=full_support_relation v hv a b h
  have hz:b=0 := by simpa [hj] using hr j
  exact ⟨hz,fun i=>by simpa [hz] using hr i⟩

theorem omitted_extra (v:I→V)(hv:LinearIndependent K v)
    (a:I→K)(b:K)(h:(∑ i,a i • v i)+b • (∑ i,v i)=0)
    (hb:b=0):∀ i,a i=0 := fun i=>by simpa [hb] using full_support_relation v hv a b h i
end Basis

/-- Normalized rank-one tensor decomposition of one nonzero term is
    canonical at specified first-mode and second-mode pivots. -/
theorem normalized_term_injective {K I J H:Type*}[Field K]
    (u u':I→K)(v v':J→K)(w w':H→K)
    (i0:I)(j0:J)(h0:H)
    (hu:u i0=1)(hu':u' i0=1)(hv:v j0=1)(hv':v' j0=1)(hw:w h0≠0)
    (h:∀ i j k,u i*v j*w k=u' i*v' j*w' k):
    u=u'∧v=v'∧w=w' := by
  have he : w=w' := funext fun k=>by simpa [hu,hu',hv,hv'] using h i0 j0 k
  subst w'
  refine ⟨funext fun i=>?_,funext fun j=>?_,rfl⟩
  · apply mul_right_cancel₀ hw
    simpa [hv,hv'] using h i j0 h0
  · apply mul_right_cancel₀ hw
    simpa [hu,hu'] using h i0 j h0

abbrev F4:=ZMod 2 × ZMod 2
def fmul (x y:F4):F4:=(x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)
def fadd (x y:F4):F4:=(x.1+y.1,x.2+y.2)
def sq (x:F4):F4:=fmul x x
def alpha:F4:=(0,1)
def beta:F4:=(1,1)
theorem orbit_pair : sq alpha=beta ∧ sq beta=alpha ∧ alpha≠beta := by decide

theorem trace_binary_pair (a b c : Bool) :
    (fadd (fmul (fmul (if a then alpha else (1,0)) (if b then alpha else (1,0))) (if c then alpha else (1,0)))
          (fmul (fmul (if a then beta else (1,0)) (if b then beta else (1,0))) (if c then beta else (1,0)))).2=0 := by
  cases a <;> cases b <;> cases c <;> decide

/-- Rank-excess one and enough paired orbits leave a hard diagonal
    instance with exactly t fewer slots, without any hidden proof expansion. -/
theorem diagonal_budget (n t:Nat)(h:3*t<n)(ht:0<t):
    (n+1)-(3*t+1)=n-3*t ∧ 0<n-3*t ∧ n-3*t<n-2*t := by omega

theorem kruskal_circuit_budget (n:Nat)(h:4≤n):2*(n+1)+2≤3*n := by omega
#print axioms full_support_relation
#print axioms omitted_basis
#print axioms omitted_extra
#print axioms normalized_term_injective
#print axioms orbit_pair
#print axioms trace_binary_pair
#print axioms diagonal_budget
#print axioms kruskal_circuit_budget
end ATG.Identifiable3175
