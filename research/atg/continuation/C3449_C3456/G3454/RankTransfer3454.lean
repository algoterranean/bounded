import RankInduct3454
namespace G3446
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.TwoSorted ATG.PaperII.BinarySharpSAT1071 PaperI.RankFormula
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

/-- Actual two historic accepted rank prefixes have identical bits at
each common row, in models of the original Sharp induction interface.
The explicit finite parameter context is paid by carrier c. -/
theorem literal_rank_copies {P:Structure}{M:Model}
    (B:Bridge P M)(H:OrderFacts M)(K:CarrierLaws B)(J:RankOrder M)
    (down:∀a b,P.le a (B.mag b)→∃u,B.mag u=a)
    (hi:∀{n:Nat}(p:BForm (n+1)),Sharp p→∀x:Env P n,ATG.BinaryPVFOL.Holds P x (ordinaryIND p))
    (letrans:∀a b c,P.le a b→P.le b c→P.le a c)
    (leSucc:∀a,P.le a (P.func .succ (fun _=>a)))
    (succMag:∀u,P.func .succ (fun _=>B.mag u)=B.mag (M.add u M.one))
    {n:Nat}(x:Env P n)(a b:Map n)(c:Term n)
    (q w i:M.Num)(R S:M.Str)
    (ha:nEnv B x a=copyNum M q w)
    (hb:sEnv B x b=copyStr M R S)
    (hn:∀j,M.le (nEnv B x a j) (B.num (value P c x)))
    (hs:∀j,M.le (M.length (sEnv B x b j)) (B.num (value P c x)))
    (hR:Eval M (rankEnvM M q w) (fun _=>R) rankFormula)
    (hS:Eval M (rankEnvM M q w) (fun _=>S) rankFormula)
    (hbound:M.le i (B.num (value P c x)))(hi':M.le i (scM M q)):
    sameRank M R S w i :=by
  have hR':= (literalRank_exact M H J q w R).mp hR
  have hS':= (literalRank_exact M H J q w S).mp hS
  have h0:Eval M (ATG.TwoSorted.push M.zero (nEnv B x a)) (sEnv B x b) rankCopyFormula:=by
    rw [ha,hb]; exact rankCopy_base_formula M J q w R S hR' hS'
  have hstep:∀u,Eval M (ATG.TwoSorted.push u (nEnv B x a)) (sEnv B x b) rankCopyFormula→
      Eval M (ATG.TwoSorted.push (M.add u M.one) (nEnv B x a)) (sEnv B x b) rankCopyFormula:=by
    rw [ha,hb]
    exact rankCopy_step_formula M q w R S hR' hS' J
  have hresult:=literal_num_induction B H K down hi letrans leSucc succMag x a b c rankCopyFormula hn hs h0 hstep i hbound
  rw [ha,hb] at hresult
  exact (rankCopyFormula_exact M q w i R S).mp hresult hi'

#print axioms literal_rank_copies
end
end G3446
