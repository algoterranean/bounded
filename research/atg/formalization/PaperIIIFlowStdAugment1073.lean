import PaperIIIGraphStandard
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.Basic

namespace PaperIII.GraphCert.FlowStd
open scoped BigOperators
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 1500000
abbrev Rel (m:Nat):=Fin m→Fin m→Prop

def out {m:Nat}(F:Rel m)(u:Fin m):Nat:=(Finset.univ.filter (F u)).card
def inc {m:Nat}(F:Rel m)(u:Fin m):Nat:=(Finset.univ.filter (fun v=>F v u)).card
def w {m:Nat}(F:Rel m)(u v:Fin m):Int:=if F u v then 1 else 0
def divg {m:Nat}(F:Rel m)(u:Fin m):Int:=(∑ v,w F u v)-(∑ v,w F v u)
def delta {m:Nat}(u v:Fin m):Int:=if u=v then 1 else 0

theorem sum_weight_out {m:Nat}(F:Rel m)(u:Fin m): (∑ v,w F u v)=(out F u:Int):=by
  simp only [out,w,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Int.ofNat_eq_coe, mul_one]

theorem sum_weight_inc {m:Nat}(F:Rel m)(u:Fin m): (∑ v,w F v u)=(inc F u:Int):=by
  simp only [inc,w,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Int.ofNat_eq_coe,mul_one]

theorem divg_counts {m:Nat}(F:Rel m)(u:Fin m):divg F u=(out F u:Int)-(inc F u:Int):=by
  rw [divg,sum_weight_out,sum_weight_inc]

def support {m:Nat}(E F:Rel m):Prop:=∀ u v,F u v→E u v

def residual {m:Nat}(E F:Rel m)(u v:Fin m):Prop:=(E u v∧¬F u v)∨F v u

def flip {m:Nat}(E F:Rel m)(a b u v:Fin m):Prop:=
  if E a b∧¬F a b then F u v∨(u=a∧v=b)
  else F u v∧¬(u=b∧v=a)

theorem flip_support {m:Nat}(E F:Rel m)(a b:Fin m)(h:support E F):
    support E (flip E F a b):=by
  intro u v hv
  unfold flip at hv
  split at hv
  · rename_i he
    rcases hv with hv|⟨rfl,rfl⟩
    · exact h _ _ hv
    · exact he.1
  · exact h _ _ hv.1

theorem flip_other {m:Nat}(E F:Rel m)(a b u v:Fin m)
    (h1:¬(u=a∧v=b))(h2:¬(u=b∧v=a)):
    flip E F a b u v↔F u v:=by
  unfold flip
  split <;> simp [h1,h2]

theorem flip_weight {m:Nat}(E F:Rel m)(a b u v:Fin m)(hr:residual E F a b):
    w (flip E F a b) u v=
      w F u v+(if E a b∧¬F a b then delta u a*delta v b else -(delta u b*delta v a)):=by
  unfold residual at hr
  by_cases h:E a b∧¬F a b
  · by_cases hu:u=a <;> by_cases hv:v=b
    · subst u;subst v
      simp [w,flip,h,h.2,delta]
    · simp [w,flip,h,hu,hv,delta]
    · simp [w,flip,h,hu,hv,delta]
    · simp [w,flip,h,hu,hv,delta]
  · have hf:F b a:=hr.resolve_left h
    by_cases hu:u=b <;> by_cases hv:v=a
    · subst u;subst v
      simp [w,flip,h,hf,delta]
    · simp [w,flip,h,hu,hv,delta]
    · simp [w,flip,h,hu,hv,delta]
    · simp [w,flip,h,hu,hv,delta]

theorem sum_delta {m:Nat}(a:Fin m):(∑ v,delta v a)=1:=by simp [delta]

theorem flip_divg {m:Nat}(E F:Rel m)(a b u:Fin m)(hr:residual E F a b):
    divg (flip E F a b) u=divg F u+delta u a-delta u b:=by
  unfold divg
  simp_rw [flip_weight E F a b _ _ hr]
  simp only [Finset.sum_add_distrib]
  by_cases h:E a b∧¬F a b
  · simp only [if_pos h,←Finset.mul_sum,←Finset.sum_mul,sum_delta,mul_one,one_mul]
    omega
  · simp only [if_neg h,Finset.sum_neg_distrib,←Finset.mul_sum,←Finset.sum_mul,sum_delta,mul_one,one_mul]
    omega

#print axioms sum_weight_out
#print axioms sum_weight_inc
#print axioms divg_counts
#print axioms flip_support
#print axioms flip_other
#print axioms flip_weight
#print axioms sum_delta
#print axioms flip_divg
end
end PaperIII.GraphCert.FlowStd
