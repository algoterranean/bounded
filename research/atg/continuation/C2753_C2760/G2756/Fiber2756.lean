import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace ATG.G2756.Fiber

variable {A B:Type} [AddCommGroup A] [AddCommGroup B]

-- Uniform full affine matrices: evaluation on independent augmented points
-- is a surjective hom (row-wise dual basis). A chosen right inverse gives
-- a literal bijection of every target fiber with the zero fiber.
def splitFiber (f:A→+B)(s:B→A)(hs:∀ b,f (s b)=b):
    A ≃ B × {a:A // f a=0} where
  toFun a := (f a,⟨a-s (f a),by rw [map_sub,hs,sub_self]⟩)
  invFun p := s p.1+p.2.1
  left_inv a := by simp
  right_inv p := by
    rcases p with ⟨b,a⟩
    have h : f (s b+a.val)=b:=by rw [map_add,hs,a.property,add_zero]
    simp only [h,Prod.mk.injEq,true_and]
    apply Subtype.ext
    simp

def restrictFiber (f:A→+B)(s:B→A)(hs:∀ b,f (s b)=b)(S:Set B):
    {a:A // f a∈S} ≃ {b:B // b∈S} × {a:A // f a=0} where
  toFun a := (⟨f a,a.property⟩,⟨a.val-s (f a),by rw [map_sub,hs,sub_self]⟩)
  invFun p := ⟨s p.1.val+p.2.val,by rw [map_add,hs,p.2.property,add_zero];exact p.1.property⟩
  left_inv a := by apply Subtype.ext;simp
  right_inv p := by
    rcases p with ⟨b,a⟩
    have h : f (s b.val+a.val)=b.val:=by rw [map_add,hs,a.property,add_zero]
    apply Prod.ext
    · apply Subtype.ext;exact h
    · apply Subtype.ext
      change s b.val+a.val-s (f (s b.val+a.val))=a.val
      rw [h];simp

theorem total_card (f:A→+B)(s:B→A)(hs:∀ b,f (s b)=b)
    [Fintype A] [Fintype B] [Fintype {a:A // f a=0}]:
    Fintype.card A=Fintype.card B*Fintype.card {a:A // f a=0}:=by
  rw [Fintype.card_congr (splitFiber f s hs),Fintype.card_prod]

theorem restrict_card (f:A→+B)(s:B→A)(hs:∀ b,f (s b)=b)(S:Set B)
    [Fintype {a:A // f a∈S}] [Fintype {b:B // b∈S}] [Fintype {a:A // f a=0}]:
    Fintype.card {a:A // f a∈S}=Fintype.card {b:B // b∈S}*Fintype.card {a:A // f a=0}:=by
  rw [Fintype.card_congr (restrictFiber f s hs S),Fintype.card_prod]

-- Basic density obstruction: if S compiles arbitrary output y, actual
-- strong-extractor joint distribution accepts all S; ideal uniform output
-- accepts only fraction rho of S. Error cannot be far smaller than delta.
theorem all_output_error (delta rho eps:ℝ)(hd:0≤delta)(hr:rho≤1)
    (extractor: |delta-delta*rho|≤eps):delta*(1-rho)≤eps:=by
  have h:0≤delta-delta*rho:=by
    rw [show delta-delta*rho=delta*(1-rho) by rw [mul_sub,mul_one]]
    exact mul_nonneg hd (sub_nonneg.mpr hr)
  rw [abs_of_nonneg h] at extractor
  rwa [mul_sub,mul_one]

#print axioms splitFiber
#print axioms restrictFiber
#print axioms total_card
#print axioms restrict_card
#print axioms all_output_error
end ATG.G2756.Fiber
