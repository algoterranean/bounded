import RankLex3462
import Local3462
namespace G3462
open G3446 ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open ATG.PAResearch.NativeDynamic2957
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 3000000

/-- Bundle the prior explicit model assumptions once. No computation
functionality or rank injectivity is a field. -/
structure SharpContext {P:Structure}{M:Model}(B:Bridge P M):Prop where
  order : OrderFacts M
  carrier : CarrierLaws B
  rankOrder : RankOrder M
  discrete : RankDiscrete M
  headerArith : HeaderArith M
  moveArith : MoveArith M
  down : ∀a b,P.le a (B.mag b)→∃u,B.mag u=a
  sharp : ∀{n:Nat}(p:BForm (n+1)),Sharp p→∀x:Env P n,ATG.BinaryPVFOL.Holds P x (ordinaryIND p)
  letrans : ∀a b c,P.le a b→P.le b c→P.le a c
  leSucc : ∀a,P.le a (P.func .succ (fun _=>a))
  succMag : ∀u,P.func .succ (fun _=>B.mag u)=B.mag (M.add u M.one)
  addZero : ∀a,M.add a M.zero=a
  addAssoc : ∀a b c,M.add (M.add a b) c=M.add a (M.add b c)

variable {P:Structure}{M:Model}(B:Bridge P M)(C:SharpContext B)
include C in
theorem rank_injective (q b s t:M.Num)(W:M.Str)
    (h:Eval M (rankEnvM M q b) (fun _=>W) rankFormula)
    (hs:M.le s (sc M q))(ht:M.le t (sc M q))
    (he:∀j,ltM M j b→(rbit M W b s j↔rbit M W b t j)):s=t:=by
  rcases C.rankOrder.trich s t with hlo|heq|hhi
  · exact False.elim (lex_excludes_same M W b s t
      (rank_lex_in_model B C.order C.carrier C.rankOrder C.discrete C.down C.sharp
        C.letrans C.leSucc C.succMag q b s t W h hlo ht) he)
  · exact heq
  · exact False.elim (lex_excludes_same M W b t s
      (rank_lex_in_model B C.order C.carrier C.rankOrder C.discrete C.down C.sharp
        C.letrans C.leSucc C.succMag q b t s W h hhi hs) (fun j hj=>(he j hj).symm))

include C in
theorem rank_cross_injective (q b s t:M.Num)(W V:M.Str)
    (h:Eval M (rankEnvM M q b) (fun _=>W) rankFormula)
    (h':Eval M (rankEnvM M q b) (fun _=>V) rankFormula)
    (hs:M.le s (sc M q))(ht:M.le t (sc M q))
    (he:∀j,ltM M j b→(rbit M W b s j↔rbit M V b t j)):s=t:=by
  have hcopy:=rank_copies_in_model B C.order C.carrier C.rankOrder C.down C.sharp
    C.letrans C.leSucc C.succMag q b t W V h h' ht
  exact rank_injective B C q b s t W h hs ht (fun j hj=>(he j hj).trans (hcopy j hj).symm)

include C in
theorem sameDest (q b n T Z i r s t:M.Num)(E W V:M.Str)
    (h:Eval M (rankEnvM M q b) (fun _=>W) rankFormula)
    (h':Eval M (rankEnvM M q b) (fun _=>V) rankFormula)
    (hs:M.le s (sc M q))(ht:M.le t (sc M q))
    (hd:∀j,M.le j b→ltI M j b→
      (M.bit (M.add (codeRowI M q b r) j) E↔rbit M W b s j))
    (hd':∀j,M.le j b→ltI M j b→
      (M.bit (M.add (codeRowI M q b r) j) E↔rbit M V b t j)):s=t:=by
  exact rank_cross_injective B C q b s t W V h h' hs ht
    (fun j hj=>(hd j hj.1 hj).symm.trans (hd' j hj.1 hj))

#print axioms rank_injective
#print axioms rank_cross_injective
#print axioms sameDest
end
end G3462
