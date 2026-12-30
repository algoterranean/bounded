import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace ATG.Truncated3195

-- Isotopy of unital associative algebras, at the multiplicative
-- monoid level (linearity of maps gives linearity of resulting map).
theorem isotopy_isomorphism {A B : Type*} [Monoid A] [Monoid B]
    (f g h : A ≃ B) (hh : ∀ a b,h (a*b)=f a*g b) :
    ∃ w:B, w*h 1=1 ∧ h 1*w=1 ∧ Function.Bijective (fun a=>w*h a) ∧
      (∀ a b,w*h (a*b)=(w*h a)*(w*h b)) := by
  let u:=f 1
  let v:=g 1
  have hf(a:A):h a=f a*v:=by simpa [v] using hh a 1
  have hg(a:A):h a=u*g a:=by simpa [u] using hh 1 a
  have hvInj : Function.Injective (fun x:B=>x*v) := by
    intro x y he
    obtain ⟨a,rfl⟩:=f.surjective x
    obtain ⟨b,rfl⟩:=f.surjective y
    change f a*v=f b*v at he
    rw [←hf a,←hf b] at he
    exact congrArg f (h.injective he)
  have huInj : Function.Injective (fun x:B=>u*x) := by
    intro x y he
    obtain ⟨a,rfl⟩:=g.surjective x
    obtain ⟨b,rfl⟩:=g.surjective y
    change u*g a=u*g b at he
    rw [←hg a,←hg b] at he
    exact congrArg g (h.injective he)
  let v':=f (h.symm 1)
  let u':=g (h.symm 1)
  have hv:v'*v=1:=by rw [←hf];exact h.apply_symm_apply 1
  have hu:u*u'=1:=by rw [←hg];exact h.apply_symm_apply 1
  have hv':v*v'=1:=hvInj (by simp [mul_assoc,hv])
  have hu':u'*u=1:=huInj (by simp [←mul_assoc,hu])
  have hw:h 1=u*v:=by simpa [u,v] using hh 1 1
  let w:=v'*u'
  have hwi:w*h 1=1:=by
    rw [hw]
    change (v'*u')*(u*v)=1
    calc
      (v'*u')*(u*v) = v'*(u'*u)*v := by simp [mul_assoc]
      _ = 1 := by rw [hu',mul_one,hv]
  have hwi':h 1*w=1:=by
    rw [hw]
    change (u*v)*(v'*u')=1
    calc
      (u*v)*(v'*u') = u*(v*v')*u' := by simp [mul_assoc]
      _ = 1 := by rw [hv',mul_one,hu]
  refine ⟨w,hwi,hwi',⟨?_,?_⟩,?_⟩
  · intro a b he
    apply h.injective
    have he':h 1*(w*h a)=h 1*(w*h b):=congrArg (fun x=>h 1*x) he
    simpa [←mul_assoc,hwi'] using he'
  · intro y
    refine ⟨h.symm (h 1*y),?_⟩
    simp [←mul_assoc,hwi]
  · intro a b
    have hfa:f a=h a*v':=by rw [hf];simp [mul_assoc,hv']
    have hgb:g b=u'*h b:=by rw [hg];simp [←mul_assoc,hu']
    rw [hh,hfa,hgb]
    simp [w,mul_assoc]

section
variable {K : Type*} [CommRing K] [CharP K 2]
/-- Exact five scalar multiplications for truncated degree three,
  valid in every characteristic-two field, not only q≥4. -/
theorem short3 (a b c x y z : K) :
    let m0:=a*x; let m1:=b*y; let m2:=c*z
    let m01:=(a+b)*(x+y);let m02:=(a+c)*(x+z)
    (m0,m0+m1+m01,m0+m1+m2+m02)=(a*x,a*y+b*x,a*z+b*y+c*x) := by
  have h2:(2:K)=0 := CharP.cast_eq_zero K 2
  dsimp
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · linear_combination (a*x+b*y)*h2
  · linear_combination (a*x+c*z)*h2
end

-- Nilpotent local parameter times a unit has the identical nilpotence
-- length; this is the exact local calculation used in monogenic descent.
theorem unit_nilpotence {R:Type*} [CommRing R] (ε:R) (u:Rˣ) (s:Nat) :
    (ε*(u:R))^s=0 ↔ ε^s=0 := by
  rw [mul_pow]
  constructor
  · intro h
    have he := congrArg (fun x:R=>x*((↑(u⁻¹):R)^s)) h
    simpa [mul_assoc,←mul_pow] using he
  · intro h;rw [h,zero_mul]

-- Scalar truncated local multiplication matrix is lower triangular
-- with repeated residue value. This holds over the polynomial ring too.
def localMat {R:Type*} [CommRing R] {s:Nat} (a:Fin s→R) (r:R) : Matrix (Fin s) (Fin s) R :=
  fun i j=>if i = j then r else if j < i then a i else 0

theorem scalar_det {R:Type*} [CommRing R] {s:Nat} (a:Fin s→R) (r:R) :
    (localMat a r).det=r^s := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [localMat]
  · intro i j hij
    have hh:i<j := hij
    simp [localMat,ne_of_lt hh,not_lt_of_ge (le_of_lt hh)]

-- Invertible row/column changes multiply a determinant polynomial by
-- constant determinants (the remaining mode is linear substitution).
theorem det_transport {R I:Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (P M Q:Matrix I I R) : (P*M*Q).det=P.det*M.det*Q.det := by
  rw [Matrix.det_mul,Matrix.det_mul]

#print axioms isotopy_isomorphism
#print axioms short3
#print axioms unit_nilpotence
#print axioms scalar_det
#print axioms det_transport
end ATG.Truncated3195
