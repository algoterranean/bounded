import RowInduct3462
namespace G3462
open G3446 ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open ATG.PAResearch.NativeDynamic2957
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def histParamsN : Map 8:=fun j=>.var (if j=0 then 0 else if j=1 then 1 else if j=2 then 2 else if j=3 then 3 else 4)
def histParamsS : Map 8:=fun j=>.var (if j=0 then 5 else 6)

theorem hist_maps {P:Structure}{M:Model}(B:Bridge P M)
    (q b n T Z:M.Num)(W V:M.Str)(qc bc nc Tc Zc Wc Vc Lc:P.Carrier)
    (hq:B.num qc=q)(hb:B.num bc=b)(hn:B.num nc=n)(hT:B.num Tc=T)(hZ:B.num Zc=Z)
    (hW:B.str Wc=W)(hV:B.str Vc=V):
    nEnv B ![qc,bc,nc,Tc,Zc,Wc,Vc,Lc] histParamsN=rowNum M q b n T Z ∧
    sEnv B ![qc,bc,nc,Tc,Zc,Wc,Vc,Lc] histParamsS=rowStr M W V :=by
  constructor
  · funext j;rcases j with _|_|_|_|j <;> simp [nEnv,histParamsN,rowNum,value,hq,hb,hn,hT,hZ]
  · funext j;cases j <;> simp [sEnv,histParamsS,rowStr,value,hW,hV]

variable {P:Structure}{M:Model}(B:Bridge P M)(C:SharpContext B)
include C in
theorem trace_compare_in_model (O:TraceOrder M)(q b n T Z i:M.Num)(E W V F:M.Str)(a v:Bool)
    (hi:M.le i Z)(hz:M.le Z T)
    (hW:History M q b n T E W F a)(hV:History M q b n Z E V F v):
    RowEqual M q b n T Z i W V:=by
  let L6:=M.add (M.length W) (M.length V)
  let L5:=M.add Z L6
  let L4:=M.add T L5
  let L3:=M.add n L4
  let L2:=M.add b L3
  let L:=M.add q L2
  have hq:M.le q L:=C.order.addL _ _
  have hL2:M.le L2 L:=C.order.addR _ _
  have hb:M.le b L:=C.order.trans _ _ _ (C.order.addL _ _) hL2
  have hL3:M.le L3 L:=C.order.trans _ _ _ (C.order.addR _ _) hL2
  have hn:M.le n L:=C.order.trans _ _ _ (C.order.addL _ _) hL3
  have hL4:M.le L4 L:=C.order.trans _ _ _ (C.order.addR _ _) hL3
  have hT:M.le T L:=C.order.trans _ _ _ (C.order.addL _ _) hL4
  have hL5:M.le L5 L:=C.order.trans _ _ _ (C.order.addR _ _) hL4
  have hZ:M.le Z L:=C.order.trans _ _ _ (C.order.addL _ _) hL5
  have hL6:M.le L6 L:=C.order.trans _ _ _ (C.order.addR _ _) hL5
  have hWL:M.le (M.length W) L:=C.order.trans _ _ _ (C.order.addL _ _) hL6
  have hVL:M.le (M.length V) L:=C.order.trans _ _ _ (C.order.addR _ _) hL6
  have hiL:M.le i L:=C.order.trans _ _ _ hi hZ
  obtain ⟨qc,hqc⟩:=B.num_onto q
  obtain ⟨bc,hbc⟩:=B.num_onto b
  obtain ⟨nc,hnc⟩:=B.num_onto n
  obtain ⟨Tc,hTc⟩:=B.num_onto T
  obtain ⟨Zc,hZc⟩:=B.num_onto Z
  obtain ⟨Wc,hWc⟩:=B.str_onto W
  obtain ⟨Vc,hVc⟩:=B.str_onto V
  obtain ⟨Lc,hLc⟩:=B.num_onto L
  let x:Env P 8:=![qc,bc,nc,Tc,Zc,Wc,Vc,Lc]
  have hLen:B.num (value P (.var 7:Term 8) x)=L:=hLc
  obtain ⟨ha,hbs⟩:=hist_maps B q b n T Z W V qc bc nc Tc Zc Wc Vc Lc hqc hbc hnc hTc hZc hWc hVc
  change nEnv B x histParamsN=rowNum M q b n T Z at ha
  change sEnv B x histParamsS=rowStr M W V at hbs
  have hN:∀j,M.le (nEnv B x histParamsN j) (B.num (value P (.var 7:Term 8) x)):=by
    rw [ha,hLen];intro j;rcases j with _|_|_|_|j
    · exact hq
    · exact hb
    · exact hn
    · exact hT
    · exact hZ
  have hS:∀j,M.le (M.length (sEnv B x histParamsS j)) (B.num (value P (.var 7:Term 8) x)):=by
    rw [hbs,hLen];intro j;cases j
    · exact hWL
    · exact hVL
  exact actual_trace_compare B C O x histParamsN histParamsS (.var 7)
    q b n T Z i E W V F a v ha hbs hN hS (hLen.symm ▸ hiL) hi hz hW hV

include C in
theorem ordered_terminal (O:TraceOrder M)(q b n T Z:M.Num)(E W V F:M.Str)(a v:Bool)
    (hz:M.le Z T)
    (hW:History M q b n T E W F a)(hV:History M q b n Z E V F v):
    Z=T∧a=v:=by
  have h:=trace_compare_in_model B C O q b n T Z Z E W V F a v (C.order.refl _) hz hW hV
  have hv:M.le (if v then q else sc M q) (sc M q):=by
    cases v
    · exact C.order.refl _
    · exact O.succLe q
  have hw:=(h.state _ hv).mpr hV.flag
  have eq:Z=T:=by
    by_cases he:Z=T
    · exact he
    · have hl:=hW.live Z ⟨hz,he⟩
      exact False.elim (by cases v; exact hl.2 hw; exact hl.1 hw)
  subst Z
  have hA:M.le (if a then q else sc M q) (sc M q):=by
    cases a
    · exact C.order.refl _
    · exact O.succLe q
  obtain ⟨s,_,hHot⟩:=(hW.shape T (C.order.refl _)).1
  have he:=((hHot _ hA).mp hW.flag).trans ((hHot _ hv).mp hw).symm
  refine ⟨rfl,?_⟩
  cases a <;> cases v <;> try rfl
  · exact False.elim (O.succNe q he)
  · exact False.elim (O.succNe q he.symm)

-- Actual literal firstRecord uniqueness at arbitrary internal dimensions,
-- horizons and words in the compatible sharp-induction model.
include C in
theorem actual_firstRecord_functionality (O:TraceOrder M)
    (q b n T q' b' n' Z:M.Num)(E W V F:M.Str)(a v:Bool)
    (h:Eval M (stepEnvI M q b n T M.zero M.zero) (stringsI M E W F) (firstRecord a))
    (h':Eval M (stepEnvI M q' b' n' Z M.zero M.zero) (stringsI M E V F) (firstRecord v)):
    T=Z∧a=v:=by
  have hW:=history_of_first M q b n T E W F a C.addZero C.addAssoc h
  have hV:=history_of_first M q' b' n' Z E V F v C.addZero C.addAssoc h'
  obtain ⟨hq,hb⟩:=actual_static_dims_unique M C.rankOrder C.headerArith q b q' b' E W V hW.static hV.static
  have hn:=C.moveArith.inj _ _ (hW.lenF.symm.trans hV.lenF)
  subst q';subst b';subst n'
  rcases C.rankOrder.trich T Z with hlt|he|hgt
  · exact ordered_terminal B C O q b n Z T E V W F v a hlt.1 hV hW |>.elim (fun hT hv=>⟨hT,hv.symm⟩)
  · exact (ordered_terminal B C O q b n T Z E W V F a v (he ▸ C.order.refl _) hW hV).elim (fun hz hv=>⟨hz.symm,hv⟩)
  · exact (ordered_terminal B C O q b n T Z E W V F a v hgt.1 hW hV).elim (fun hz hv=>⟨hz.symm,hv⟩)

#print axioms hist_maps
#print axioms trace_compare_in_model
#print axioms ordered_terminal
#print axioms actual_firstRecord_functionality
end
end G3462
