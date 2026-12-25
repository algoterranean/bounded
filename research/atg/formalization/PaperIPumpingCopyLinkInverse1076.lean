import PaperIPumpingCopyLinkDistinct1076

/-! Inverse routing of a copied edge is unique provided the ordinary old
parent of the upper root is not in the context and that of the lower root
is not in the inside block. Those are actual boundary facts to be proved
from the supplied old parse, not additional combinatorial count axioms. -/
namespace ATG.PaperIPumpingCopyLinks1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 1600000

def ParentDescriptor (M:Model)(a b tag j d:M.Num):Prop:=
  ((tag=M.zero∨tag=nv M 2)→j=M.zero)∧
  (tag=M.one→d≠a)∧(tag=nv M 2→d≠b)

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem inverse_routed_unique (k a b tag j d tg i e tag' j' r':M.Num)
    (hP:ParentDescriptor M a b tag j d)(hQ:ParentDescriptor M a b tg i e)
    (hR:Routed M k a b tag j d tag' j' r')
    (hS:Routed M k a b tg i e tag' j' r'):
    tag=tg∧j=i∧d=e:=by
  obtain ⟨h01,h02,h12⟩:=tags_distinct A HV ss
  have hs0 (x:M.Num):suc M x≠M.zero:=A.B1 x
  have hsi : suc M j=suc M i→j=i:=A.B2 _ _
  unfold ParentDescriptor at hP hQ
  unfold Routed at hR hS
  unfold strict at hR hS
  grind

#print axioms inverse_routed_unique
end
end ATG.PaperIPumpingCopyLinks1076
