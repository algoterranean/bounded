import PaperIPumpingPlacement1076
import PaperIPumpingFactor1075

namespace ATG.PaperIPumpingRootPlacement1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingInterval1076 ATG.PaperIPumpingContextShift1075 ATG.PaperIPumpingLiteral1072
noncomputable section
variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem outside_root_placement (n p k u v x y z:M.Num)(HF:Factor M n p u v x y z):
    Placement M k u v x y z M.zero M.zero M.zero n M.zero (RepLength M k u v x y z):=by
  refine Or.inl ⟨rfl,Or.inr (Or.inr ⟨?_,?_⟩)⟩
  · refine ⟨one_positive A HV ss,M.zero,A.B9 _,?_,?_⟩
    · exact A.B3 _
    · simp [block,zero_mul A HV ss,A.B3]
  · refine ⟨one_positive A HV ss,z,le_refl A _,?_,?_⟩
    · exact HF.1
    · simp [block,rightAt,leftAt,RepLength,zero_mul A HV ss,A.B3,zero_add A HV ss]

theorem inner_root_zero_placement (v x y:M.Num):
    Placement M M.zero M.zero v x y M.zero (nv M 2) M.zero v (M.add v x)
      M.zero (RepLength M M.zero M.zero v x y M.zero):=by
  refine Or.inr (Or.inr ⟨rfl,⟨?_,?_⟩⟩)
  · refine ⟨one_positive A HV ss,M.zero,A.B9 _,?_,?_⟩
    · simp [block,first,zero_add A HV ss,A.B3]
    · simp [block,leftAt,zero_mul A HV ss,zero_add A HV ss,A.B3]
  · refine ⟨one_positive A HV ss,x,le_refl A _,?_,?_⟩
    · simp [block,first,zero_add A HV ss]
    · simp [block,leftAt,RepLength,zero_mul A HV ss,zero_add A HV ss,A.B3]

theorem context_root_placement (k v x y:M.Num)(hk:strict M M.zero k):
    Placement M k M.zero v x y M.zero M.one M.zero M.zero (M.add (M.add v x) y)
      M.zero (RepLength M k M.zero v x y M.zero):=by
  have hOne:=one_le_positive A HV ss k hk
  obtain ⟨r,hr⟩:=(le_difference A HV ss M.one k).mp hOne
  have hR:strict M r k:=by
    have h:=add_strict_left A HV ss M.zero M.one r (one_positive A HV ss)
    rw [A.B3,add_comm A HV ss r M.one,hr] at h
    exact h
  have hs:suc M M.zero=M.one:=nv_one A HV ss
  refine Or.inr (Or.inl ⟨rfl,r,hR.1,by rw [hs,hr],Or.inr (Or.inr ⟨?_,?_⟩)⟩)
  · refine ⟨hk,M.zero,A.B9 _,?_,?_⟩
    · exact A.B3 _
    · simp [block,zero_mul A HV ss,A.B3]
  · refine ⟨hR,y,le_refl A _,?_,?_⟩
    · simp [block,mid,first,zero_add A HV ss]
    · have hK:suc M r=k:=by rw [←hr,add_comm A HV ss];rfl
      have he:M.mul k y=M.add (M.mul r y) y:=by rw [←hK,suc_mul A HV ss,add_comm A HV ss]
      simp only [block,leftAt,RepLength,zero_add A HV ss,A.B3,he]
      exact add_assoc A HV ss _ _ _

#print axioms outside_root_placement
#print axioms inner_root_zero_placement
#print axioms context_root_placement
end
end ATG.PaperIPumpingRootPlacement1076
