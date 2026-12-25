import PaperIPumpingMergeSpanSemantics1076
import PaperIPumpingMergeGrammar1076

/-! Actual represented origin, relocated span, rerouted link and final
physical row creation combined. The remaining premises are exactly the
source geometric local statements, with no guessed new record. -/
namespace ATG.PaperIPumpingFieldMerge1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingInterval1076
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyOrigin1075
open ATG.PaperIPumpingCopyLinks1076
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

/-- Local geometry, independent of the final encoded row word. For each
actual origin there is a legal relocated interval; actual link relation
has a unique value for the parent and two child fields; supplied literal
new-row relations satisfy the local parse conditions. -/
theorem physical_copy_from_local (M:Model)(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
    (q n h k u v x y z a b:M.Num)(D:Masks M h)(P F T B W:M.Str)
    (HC:Check M q n h P F T B)(hx:strict M M.zero x)
    (hn':strict M M.zero (RepLength M k u v x y z))
    (hCount:suc M (copySize M D.out.total D.ctx.total D.inn.total k)=
      M.mul (nv M 2) (RepLength M k u v x y z))
    (hRegion:∀ O:M.Str,OriginTable M D k O→
      ∀ t tag j r lo hi,M.bit (originIdx M t tag j r) O→
        Span M (capM M q n h) P r lo hi→Region M k u v x y z tag j lo hi)
    (hLinks:∀ O:M.Str,OriginTable M D k O→
      ∀ t,strict M t (copySize M D.out.total D.ctx.total D.inn.total k)→
        ∀ f:Nat,f=3∨f=4∨f=5→
        ∃ w,M.le w (capM M q (RepLength M k u v x y z) (copySize M D.out.total D.ctx.total D.inn.total k))∧
          LinkSem M h k a b P O t (nv M f) w∧
          ∀ w',M.le w' (capM M q (RepLength M k u v x y z) (copySize M D.out.total D.ctx.total D.inn.total k))→
            LinkSem M h k a b P O t (nv M f) w'→w'=w)
    (hLocal:∀ O S L:M.Str,OriginTable M D k O→
      ActualSpanTable M k u v x y z (capM M q n h) h (copySize M D.out.total D.ctx.total D.inn.total k) P O S→
      ActualLinkTable M (copySize M D.out.total D.ctx.total D.inn.total k) h k a b
        (capM M q (RepLength M k u v x y z) (copySize M D.out.total D.ctx.total D.inn.total k)) P O L→
      MergeRoot M h k (capM M q n h) (RepLength M k u v x y z) O P S L ∧
      ∀ t,strict M t (copySize M D.out.total D.ctx.total D.inn.total k)→
        MergeRow M h k (capM M q n h) q (RepLength M k u v x y z)
          (copySize M D.out.total D.ctx.total D.inn.total k) O P S L W T B t):
    ∃ Y:M.Str,Check M q (RepLength M k u v x y z) (copySize M D.out.total D.ctx.total D.inn.total k) Y W T B:=by
  let N:=copySize M D.out.total D.ctx.total D.inn.total k
  let C:=capM M q (RepLength M k u v x y z) N
  obtain ⟨O,hO⟩:=actual_origin_table A HV ss D k
  obtain ⟨S,hS⟩:=actual_span A HV ss k u v x y z (capM M q n h) h N P O
  obtain ⟨L,hL⟩:=actual_link A HV ss N h k a b C P O
  have hSS:=actual_span_shape A HV ss HC D k u v x y z O S hx hO hS (hRegion O hO)
  have hLL:=actual_link_shape A HV ss N h k a b C P O L hL (hLinks O hO)
  obtain ⟨hRoot,hRows⟩:=hLocal O S L hO hS hL
  exact assembled_check A HV ss D k q n _ O P S L F W T B HC hO hSS hLL hn' hCount hRoot hRows

#print axioms physical_copy_from_local
end
end ATG.PaperIPumpingFieldMerge1076
