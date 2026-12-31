import RankTransfer3454
namespace G3446
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.TwoSorted ATG.PaperII.BinarySharpSAT1071 PaperI.RankFormula
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def rankParamsN : Map 5:=fun j=>.var (if j=0 then 0 else 1)
def rankParamsS : Map 5:=fun j=>.var (if j=0 then 2 else 3)
theorem rank_maps {P:Structure}{M:Model}(B:Bridge P M)
    (q b:M.Num)(R S:M.Str)(qc bc Rc Sc C:P.Carrier)
    (hq:B.num qc=q)(hb:B.num bc=b)(hR:B.str Rc=R)(hS:B.str Sc=S):
    nEnv B ![qc,bc,Rc,Sc,C] rankParamsN=copyNum M q b ∧
    sEnv B ![qc,bc,Rc,Sc,C] rankParamsS=copyStr M R S :=by
  constructor <;> funext j <;> by_cases h:j=0 <;>
    simp [nEnv,sEnv,rankParamsN,rankParamsS,copyNum,copyStr,h,value,hq,hb,hR,hS]

/-- No assumed parameter carrier or old induction axiom: construct one
common dominating numeric length by addition of all represented values,
then select its actual carrier from the exact length-image Bridge. -/
theorem rank_copies_in_model {P:Structure}{M:Model}
    (B:Bridge P M)(H:OrderFacts M)(K:CarrierLaws B)(J:RankOrder M)
    (down:∀a b,P.le a (B.mag b)→∃u,B.mag u=a)
    (hi:∀{n:Nat}(p:BForm (n+1)),Sharp p→∀x:Env P n,ATG.BinaryPVFOL.Holds P x (ordinaryIND p))
    (letrans:∀a b c,P.le a b→P.le b c→P.le a c)
    (leSucc:∀a,P.le a (P.func .succ (fun _=>a)))
    (succMag:∀u,P.func .succ (fun _=>B.mag u)=B.mag (M.add u M.one))
    (q b i:M.Num)(R S:M.Str)
    (hR:Eval M (rankEnvM M q b) (fun _=>R) rankFormula)
    (hS:Eval M (rankEnvM M q b) (fun _=>S) rankFormula)
    (hi':M.le i (scM M q)):
    sameRank M R S b i :=by
  obtain ⟨qc,hqc⟩:=B.num_onto q
  obtain ⟨bc,hbc⟩:=B.num_onto b
  obtain ⟨Rc,hRc⟩:=B.str_onto R
  obtain ⟨Sc,hSc⟩:=B.str_onto S
  let D:=M.add (M.length S) i
  let E:=M.add (M.length R) D
  let F:=M.add b E
  let L:=M.add q F
  have hq:M.le q L:=H.addL _ _
  have hF:M.le F L:=H.addR _ _
  have hb:M.le b L:=H.trans _ _ _ (H.addL _ _) hF
  have hE:M.le E L:=H.trans _ _ _ (H.addR _ _) hF
  have hRlen:M.le (M.length R) L:=H.trans _ _ _ (H.addL _ _) hE
  have hD:M.le D L:=H.trans _ _ _ (H.addR _ _) hE
  have hSlen:M.le (M.length S) L:=H.trans _ _ _ (H.addL _ _) hD
  have hiL:M.le i L:=H.trans _ _ _ (H.addR _ _) hD
  obtain ⟨C,hC⟩:=B.num_onto L
  let x:Env P 5:=![qc,bc,Rc,Sc,C]
  have hLen:B.num (value P (.var 4:Term 5) x)=L:=hC
  obtain ⟨ha,hbmap⟩:=rank_maps B q b R S qc bc Rc Sc C hqc hbc hRc hSc
  have hn:∀j,M.le (nEnv B x rankParamsN j) (B.num (value P (.var 4:Term 5) x)):=by
    change nEnv B x rankParamsN=copyNum M q b at ha
    rw [ha,hLen]
    intro j
    by_cases hj:j=0
    · simpa [copyNum,hj] using hq
    · simpa [copyNum,hj] using hb
  have hs:∀j,M.le (M.length (sEnv B x rankParamsS j)) (B.num (value P (.var 4:Term 5) x)):=by
    change sEnv B x rankParamsS=copyStr M R S at hbmap
    rw [hbmap,hLen]
    intro j
    by_cases hj:j=0
    · simpa [copyStr,hj] using hRlen
    · simpa [copyStr,hj] using hSlen
  exact literal_rank_copies B H K J down hi letrans leSucc succMag x rankParamsN rankParamsS
    (.var 4) q b i R S ha hbmap hn hs hR hS (hLen.symm ▸ hiL) hi'

#print axioms rank_maps
#print axioms rank_copies_in_model
end
end G3446
