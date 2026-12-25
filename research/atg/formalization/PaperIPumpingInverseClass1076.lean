import PaperIPumpingEdgeExist1076

namespace ATG.PaperIPumpingInverseClass1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.RelDFA ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingParent1075 ATG.PaperIPumpingPartition1075
open ATG.PaperIPumpingBoundary1076 ATG.PaperIPumpingEdgeExist1076

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (HC : Check M q n N P W T B)
include HC

theorem parent_middle_nonroot (R : RUN M) (a j v lo hi lo' hi' : M.Num)
    (ha : strict M a N) (hj : strict M j N) (hj0 : j≠M.zero) (hja : j≠a)
    (hA : Span M (capM M q n N) P a lo hi)
    (hP : Parent M (capM M q n N) P j v)
    (hM : Middle M (capM M q n N) P lo hi lo' hi' j) :
    Middle M (capM M q n N) P lo hi lo' hi' v := by
  refine ⟨?_,parent_outside F HV S HC lo' hi' j v hj hj0 hP hM.2⟩
  by_contra hO
  exact hja (boundary_unique F HV S HC R a j v lo hi ha hj hj0 hA hP hM.1 hO)

theorem parent_inner_nonroot (R : RUN M) (b j v lo' hi' : M.Num)
    (hb : strict M b N) (hj : strict M j N) (hj0 : j≠M.zero) (hjb : j≠b)
    (hB : Span M (capM M q n N) P b lo' hi')
    (hP : Parent M (capM M q n N) P j v)
    (hI : Inside M (capM M q n N) P lo' hi' j) :
    Inside M (capM M q n N) P lo' hi' v := by
  by_contra hO
  exact hjb (boundary_unique F HV S HC R b j v lo' hi' hb hj hj0 hB hP hI hO)

theorem inner_root_nonzero (R : RUN M) (a b lo hi lo' hi' : M.Num)
    (ha : strict M a N) (hb : strict M b N) (hne : a≠b)
    (hA : Span M (capM M q n N) P a lo hi) (hB : Span M (capM M q n N) P b lo' hi')
    (hn : M.le lo lo'∧M.le hi' hi) :
    b≠M.zero := by
  intro h0
  have hle := inside_index F HV S HC R a b lo hi ha hb hA ⟨lo',hi',hB,hn⟩
  rw [h0] at hle
  exact hne ((F.B7 _ _ hle (F.B9 _)).trans h0.symm)

theorem parent_inner_root_middle (R : RUN M) (a b v lo hi lo' hi' : M.Num)
    (ha : strict M a N) (hb : strict M b N) (hne : a≠b)
    (hA : Span M (capM M q n N) P a lo hi) (hB : Span M (capM M q n N) P b lo' hi')
    (hn : M.le lo lo'∧M.le hi' hi)
    (hP : Parent M (capM M q n N) P b v) :
    Middle M (capM M q n N) P lo hi lo' hi' v := by
  have hb0 := inner_root_nonzero F HV S HC R a b lo hi lo' hi' ha hb hne hA hB hn
  refine ⟨?_,parent_span_outside_self F HV S HC b v lo' hi' hb hb0 hB hP⟩
  by_contra hO
  exact hne (boundary_unique F HV S HC R a b v lo hi ha hb hb0 hA hP
    ⟨lo',hi',hB,hn⟩ hO).symm

#print axioms parent_middle_nonroot
#print axioms parent_inner_nonroot
#print axioms inner_root_nonzero
#print axioms parent_inner_root_middle
end ATG.PaperIPumpingInverseClass1076
