import Live3462
import NativeBinder3189
import PaperITerminalFormula
namespace G3462
open G3446 ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.NativeBinder3189
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def LiveAt (M:Model)(q b n T i:M.Num)(W:M.Str):Prop:=
  ¬M.bit (stateAtI M q b n T i q) W ∧
  ¬M.bit (stateAtI M q b n T i (sc M q)) W

structure History (M:Model)(q b n T:M.Num)(E W F:M.Str)(v:Bool):Prop where
  static : Eval M (rankEnvM M q b) (fun j=>if j=0 then E else W) (staticFormula .decision)
  rank : Eval M (rankEnvM M q b) (fun _=>W) rankFormula
  lenF : M.length F=sc M n
  init : initialI3029 M q b n T W
  shape : ∀i,M.le i T→shapeI2997 M q b n T i W
  step : ∀i,ltI M i T→stepI M q b n T i E W F
  live : ∀i,ltI M i T→LiveAt M q b n T i W
  flag : M.bit (stateAtI M q b n T T (if v then q else sc M q)) W

theorem boundShape (M:Model)(q b n T i:M.Num)(E W F:M.Str)
    (hz:∀a,M.add a M.zero=a)(ha:∀a b c,M.add (M.add a b) c=M.add a (M.add b c)):
    Eval M (ATG.TwoSorted.push i (stepEnvI M q b n T M.zero M.zero)) (stringsI M E W F)
      (dynShape .decision (fun e=>.var (e-1)) 1)↔shapeI2997 M q b n T i W:=by
  rw [←bindShape3189,formulaRename3189]
  have he:(ATG.TwoSorted.push i (stepEnvI M q b n T M.zero M.zero))∘bindRow3189=stepEnvI M q b n T i M.zero:=by
    funext k;rcases k with _|_|_|_|_|k<;>rfl
  rw [he]
  exact shapeExact2997 M q b n T i E W F hz ha

theorem boundStep (M:Model)(q b n T i:M.Num)(E W F:M.Str):
    Eval M (ATG.TwoSorted.push i (stepEnvI M q b n T M.zero M.zero)) (stringsI M E W F)
      (dynStep .decision (fun e=>.var (e-1)) 1)↔stepI M q b n T i E W F:=by
  rw [←bindStep3189,formulaRename3189]
  have he:(ATG.TwoSorted.push i (stepEnvI M q b n T M.zero M.zero))∘bindRow3189=stepEnvI M q b n T i M.zero:=by
    funext k;rcases k with _|_|_|_|_|k<;>rfl
  rw [he]
  exact dynStepExact M q b n T i E W F

theorem static_env (M:Model)(q b n T:M.Num)(E W F:M.Str):
    Eval M (stepEnvI M q b n T M.zero M.zero) (stringsI M E W F) (staticFormula .decision)↔
    Eval M (rankEnvM M q b) (fun j=>if j=0 then E else W) (staticFormula .decision):=by
  apply formula_local (staticFormula .decision) (staticFormula_scoped .decision)
  · intro j hj;interval_cases j <;> rfl
  · intro j hj;interval_cases j <;> rfl

theorem history_of_first (M:Model)(q b n T:M.Num)(E W F:M.Str)(v:Bool)
    (hz:∀a,M.add a M.zero=a)(ha:∀a b c,M.add (M.add a b) c=M.add a (M.add b c))
    (h:Eval M (stepEnvI M q b n T M.zero M.zero) (stringsI M E W F) (firstRecord v)):
    History M q b n T E W F v:=by
  have hst:Eval M (stepEnvI M q b n T M.zero M.zero) (stringsI M E W F) (staticFormula .decision):=h.1.1
  have hstatic:=(static_env M q b n T E W F).mp hst
  have hrank:Eval M (rankEnvM M q b) (fun _=>W) rankFormula:=by
    have hR:=hstatic.1
    rw [renameSformula_eval] at hR
    exact hR
  have hbody:Eval M (stepEnvI M q b n T M.zero M.zero) (stringsI M E W F) (dynamicBodyFormula .decision):=h.1.2
  have hlen:M.length F=sc M n :=hbody.1
  have hinit:Eval M (stepEnvI M q b n T M.zero M.zero) (stringsI M E W F) (dynInitial .decision 0):=hbody.2.2.2.2.1
  have hshape:∀i,M.le i T→Eval M (ATG.TwoSorted.push i (stepEnvI M q b n T M.zero M.zero))
    (stringsI M E W F) (dynShape .decision (fun e=>.var (e-1)) 1):=hbody.2.2.2.2.2.1
  have hstep:∀i,M.le i T→ltI M i T→Eval M (ATG.TwoSorted.push i (stepEnvI M q b n T M.zero M.zero))
    (stringsI M E W F) (dynStep .decision (fun e=>.var (e-1)) 1):=hbody.2.2.2.2.2.2
  have hlive:ltI M M.zero T∧∀i,M.le i T→ltI M i T→LiveAt M q b n T i W:=h.2.1
  have hflag:M.bit (stateAtI M q b n T T (if v then q else sc M q)) W:=by cases v <;> exact h.2.2
  exact ⟨hstatic,hrank,hlen,(initialExact3029 M q b n T E W F).mp hinit,
    fun i hi=>(boundShape M q b n T i E W F hz ha).mp (hshape i hi),
    fun i hi=>(boundStep M q b n T i E W F).mp (hstep i hi.1 hi),
    fun i hi=>hlive.2 i hi.1 hi,hflag⟩

/-- From the exact one-hot state and both absent terminal flags, the
state is live. Uses only elementary discreteness/trichotomy. -/
theorem live_state (M:Model)(J:RankOrder M)(D:RankDiscrete M)(q b n T i s:M.Num)(W:M.Str)
    (hs:M.le s (sc M q))(hb:M.bit (stateAtI M q b n T i s) W)(hl:LiveAt M q b n T i W):
    ltI M s q:=by
  by_cases h:s=sc M q
  · exact False.elim (hl.2 (h ▸ hb))
  · rcases D.ltSucc s q ⟨hs,h⟩ with he|hlt
    · exact False.elim (hl.1 (he ▸ hb))
    · exact hlt

variable {P:Structure}{M:Model}(B:Bridge P M)(C:SharpContext B)
include C in
theorem stepLiveUnique (q b n T Z i:M.Num)(e W V F:M.Str)(a v:Bool)
    (h:RowEqual M q b n T Z i W V)(hi:ltI M i Z)(hz:M.le Z T)
    (nextBound:M.le (sc M i) Z)
    (hW:History M q b n T e W F a)(hV:History M q b n Z e V F v)
    (hiT:ltI M i T):
    RowEqual M q b n T Z (sc M i) W V:=by
  obtain ⟨s,hs,hb,hgo,_⟩:=hW.step i hiT
  obtain ⟨t,ht,hbt,hgot,_⟩:=hV.step i hi
  have hshapeV:=hV.shape i hi.1
  obtain ⟨x,_,hxb⟩:=hshapeV.1
  have he:s=t:=((hxb s hs).mp ((h.state s hs).mp hb)).trans ((hxb t ht).mp hbt).symm
  subst t
  have hs':=live_state M C.rankOrder C.discrete q b n Z i s V hs hbt (hV.live i hi)
  exact liveUnique B C q b n T Z i s e W V F h hi.1 hz
    (hW.shape i hiT.1) (hW.shape (sc M i) (C.order.trans _ _ _ nextBound hz))
    (hV.shape (sc M i) nextBound) hW.rank hV.rank (hgo hs') (hgot hs')

#print axioms boundShape
#print axioms boundStep
#print axioms static_env
#print axioms history_of_first
#print axioms live_state
#print axioms stepLiveUnique
end
end G3462
