import Header3462
namespace G3462
open G3446 ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def rankLex (M:Model)(W:M.Str)(b s t:M.Num):Prop:=
  ∃p,ltM M p b∧ ¬rbit M W b s p∧rbit M W b t p∧
    ∀j,ltM M j p→(rbit M W b s j↔rbit M W b t j)

theorem rankLex_trans (M:Model)(J:RankOrder M)(W:M.Str)(b s t u:M.Num)
    (h:rankLex M W b s t)(h':rankLex M W b t u):rankLex M W b s u:=by
  obtain ⟨p,hpb,h0,h1,hpre⟩:=h
  obtain ⟨q,hqb,h0',h1',hpre'⟩:=h'
  rcases J.trich p q with hpq|he|hqp
  · exact ⟨p,hpb,h0,(hpre' p hpq).mp h1,fun j hj=>(hpre j hj).trans (hpre' j (J.lttrans _ _ _ hj hpq))⟩
  · subst q;exact False.elim (h0' h1)
  · exact ⟨q,hqb,fun z=>h0' ((hpre q hqp).mp z),h1',fun j hj=>(hpre j (J.lttrans _ _ _ hj hqp)).trans (hpre' j hj)⟩

theorem rankLex_step (M:Model)(q b i:M.Num)(W:M.Str)(h:rankLocalM M q b W)
    (hi:ltM M i (scM M q)):rankLex M W b i (scM M i):=by
  obtain ⟨p,hp,h0,h1,hpre,_⟩:=h.2.2.2.2 i hi
  exact ⟨p,hp,h0,h1,hpre⟩

structure RankDiscrete (M:Model):Prop where
  noBelowZero : ∀i,¬ltM M i M.zero
  ltSucc : ∀s i,ltM M s (scM M i)→s=i∨ltM M s i

def rankLexFormula : Formula :=
  (imp (PaperI.NativeFormula.and
        (PaperI.NativeFormula.le (free 0) (PaperI.NativeFormula.succ (free 1)))
        (PaperI.NativeFormula.lt (free 3) (free 0)))
    (existsN (free 2) fun p=>
      PaperI.NativeFormula.and (PaperI.NativeFormula.lt p (free 2))
       (PaperI.NativeFormula.and
        (PaperI.NativeFormula.not (bit (rankAddr (free 2) (free 3) p) 0))
        (PaperI.NativeFormula.and
          (bit (rankAddr (free 2) (free 0) p) 0)
          (all (free 2) fun j=>imp (PaperI.NativeFormula.lt j p)
            (PaperI.NativeFormula.iff (bit (rankAddr (free 2) (free 3) j) 0)
              (bit (rankAddr (free 2) (free 0) j) 0))))))) 0

def lexNum (M:Model)(q b s:M.Num):NEnv M
  | 0=>q | 1=>b | _=>s

theorem rankLexFormula_exact (M:Model)(J:RankOrder M)(q b s i:M.Num)(W:M.Str):
    Eval M (ATG.TwoSorted.push i (lexNum M q b s)) (fun _=>W) rankLexFormula↔
      (M.le i (scM M q)∧ltM M s i→ rankLex M W b s i):=by
  simp only [rankLexFormula,imp,PaperI.NativeFormula.and,PaperI.NativeFormula.le,PaperI.NativeFormula.lt,
    free,PaperI.NativeFormula.succ,PaperI.NativeFormula.not,existsN,all,PaperI.NativeFormula.iff,
    bit,rankAddr,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,PaperI.NativeFormula.one,
    Eval,ATG.TwoSorted.evalTerm,ATG.TwoSorted.push,lexNum,scM,ltM,rankLex,rbit]
  apply imp_congr Iff.rfl
  constructor
  · rintro ⟨p,_,hp,h0,h1,hpre⟩
    refine ⟨p,hp,h0,h1,?_⟩
    intro j hj
    have hB:=J.lttrans _ _ _ hj hp
    exact ⟨(hpre j hB.1 hj).1,(hpre j hB.1 hj).2⟩
  · rintro ⟨p,hp,h0,h1,hpre⟩
    exact ⟨p,hp.1,hp,h0,h1,fun j _ hj=>⟨(hpre j hj).mp,(hpre j hj).mpr⟩⟩

theorem rankLex_base_formula (M:Model)(J:RankOrder M)(D:RankDiscrete M)(q b s:M.Num)(W:M.Str):
    Eval M (ATG.TwoSorted.push M.zero (lexNum M q b s)) (fun _=>W) rankLexFormula:=
  (rankLexFormula_exact M J q b s M.zero W).mpr (fun h=>(D.noBelowZero s h.2).elim)

theorem rankLex_step_formula (M:Model)(J:RankOrder M)(D:RankDiscrete M)(q b s i:M.Num)(W:M.Str)
    (hr:rankLocalM M q b W)
    (h:Eval M (ATG.TwoSorted.push i (lexNum M q b s)) (fun _=>W) rankLexFormula):
    Eval M (ATG.TwoSorted.push (scM M i) (lexNum M q b s)) (fun _=>W) rankLexFormula:=by
  apply (rankLexFormula_exact M J q b s _ W).mpr
  intro hb
  have hi:=J.succ_bound _ _ hb.1
  rcases D.ltSucc s i hb.2 with he|hs
  · subst s;exact rankLex_step M q b i W hr hi
  · exact rankLex_trans M J W b s i _ ((rankLexFormula_exact M J q b s i W).mp h ⟨hi.1,hs⟩)
      (rankLex_step M q b i W hr hi)

def lexParamsN : Map 5:=fun j=>.var (if j=0 then 0 else if j=1 then 1 else 2)
def lexParamsS : Map 5:=fun _=>.var 3

theorem lex_maps {P:Structure}{M:Model}(B:Bridge P M)
    (q b s:M.Num)(W:M.Str)(qc bc ss Wc C:P.Carrier)
    (hq:B.num qc=q)(hb:B.num bc=b)(hs:B.num ss=s)(hw:B.str Wc=W):
    nEnv B ![qc,bc,ss,Wc,C] lexParamsN=lexNum M q b s ∧
    sEnv B ![qc,bc,ss,Wc,C] lexParamsS=(fun _=>W) :=by
  constructor
  · funext j;rcases j with _|_|j <;> simp [nEnv,lexParamsN,lexNum,value,hq,hb,hs]
  · funext j;simp [sEnv,lexParamsS,value,hw]

/-- Rank rows in actual historical rankFormula are strictly lex-increasing
under the original SharpExtra induction, with actual length-image contexts
and no power/standard-rank-value interpretation. -/
theorem rank_lex_in_model {P:Structure}{M:Model}
    (B:Bridge P M)(H:OrderFacts M)(K:CarrierLaws B)(J:RankOrder M)(D:RankDiscrete M)
    (down:∀a b,P.le a (B.mag b)→∃u,B.mag u=a)
    (hi:∀{n:Nat}(p:BForm (n+1)),Sharp p→∀x:Env P n,ATG.BinaryPVFOL.Holds P x (ordinaryIND p))
    (letrans:∀a b c,P.le a b→P.le b c→P.le a c)
    (leSucc:∀a,P.le a (P.func .succ (fun _=>a)))
    (succMag:∀u,P.func .succ (fun _=>B.mag u)=B.mag (M.add u M.one))
    (q b s i:M.Num)(W:M.Str)
    (hR:Eval M (rankEnvM M q b) (fun _=>W) rankFormula)
    (hs:ltM M s i)(hi':M.le i (scM M q)):
    rankLex M W b s i :=by
  let v:=M.add (M.length W) i
  let u:=M.add s v
  let t:=M.add b u
  let L:=M.add q t
  have hq:M.le q L:=H.addL _ _
  have ht:M.le t L:=H.addR _ _
  have hb:M.le b L:=H.trans _ _ _ (H.addL _ _) ht
  have hu:M.le u L:=H.trans _ _ _ (H.addR _ _) ht
  have hss:M.le s L:=H.trans _ _ _ (H.addL _ _) hu
  have hv:M.le v L:=H.trans _ _ _ (H.addR _ _) hu
  have hWL:M.le (M.length W) L:=H.trans _ _ _ (H.addL _ _) hv
  have hiL:M.le i L:=H.trans _ _ _ (H.addR _ _) hv
  obtain ⟨qc,hqc⟩:=B.num_onto q
  obtain ⟨bc,hbc⟩:=B.num_onto b
  obtain ⟨ss,hss'⟩:=B.num_onto s
  obtain ⟨Wc,hWc⟩:=B.str_onto W
  obtain ⟨C,hC⟩:=B.num_onto L
  let x:Env P 5:=![qc,bc,ss,Wc,C]
  have hLen:B.num (value P (.var 4:Term 5) x)=L:=hC
  obtain ⟨ha,hbs⟩ := lex_maps B q b s W qc bc ss Wc C hqc hbc hss' hWc
  change nEnv B x lexParamsN=lexNum M q b s at ha
  change sEnv B x lexParamsS=(fun _=>W) at hbs
  have hn:∀j,M.le (nEnv B x lexParamsN j) (B.num (value P (.var 4:Term 5) x)):=by
    rw [ha,hLen];intro j;rcases j with _|_|j
    · exact hq
    · exact hb
    · exact hss
  have hS:∀j,M.le (M.length (sEnv B x lexParamsS j)) (B.num (value P (.var 4:Term 5) x)):=by
    rw [hbs,hLen];exact fun _=>hWL
  have hb0:Eval M (ATG.TwoSorted.push M.zero (nEnv B x lexParamsN)) (sEnv B x lexParamsS) rankLexFormula:=by
    rw [ha,hbs];exact rankLex_base_formula M J D q b s W
  have hR':= (literalRank_exact M H J q b W).mp hR
  have hstep:∀i,Eval M (ATG.TwoSorted.push i (nEnv B x lexParamsN)) (sEnv B x lexParamsS) rankLexFormula→
      Eval M (ATG.TwoSorted.push (M.add i M.one) (nEnv B x lexParamsN)) (sEnv B x lexParamsS) rankLexFormula:=by
    rw [ha,hbs];exact fun j h=>rankLex_step_formula M J D q b s j W hR' h
  have hfinal:=literal_num_induction B H K down hi letrans leSucc succMag
    x lexParamsN lexParamsS (.var 4) rankLexFormula hn hS hb0 hstep i (hLen.symm ▸ hiL)
  rw [ha,hbs] at hfinal
  exact (rankLexFormula_exact M J q b s i W).mp hfinal ⟨hi',hs⟩

theorem lex_excludes_same (M:Model)(W:M.Str)(b s t:M.Num)
    (h:rankLex M W b s t)
    (he:∀j,ltM M j b→(rbit M W b s j↔rbit M W b t j)):False:=by
  obtain ⟨p,hp,h0,h1,_⟩:=h
  exact h0 ((he p hp).mpr h1)

#print axioms rankLex_trans
#print axioms rankLex_step
#print axioms rankLexFormula_exact
#print axioms rankLex_base_formula
#print axioms rankLex_step_formula
#print axioms lex_maps
#print axioms rank_lex_in_model
#print axioms lex_excludes_same
end
end G3462
