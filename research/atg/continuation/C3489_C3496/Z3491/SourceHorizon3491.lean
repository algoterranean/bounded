import SourceReply3459
import RankCopies3237
import Outcome3277
namespace ATG.PAResearch.Z3491
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2541 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237
open ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3269 ATG.PAResearch.L3277 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3459
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Derive the actual original source firstRecord at its OWN historical
-- dimensions and with a literal clock bound, from ordinary correct
-- source totality. No oracle sign, no wrapper history used.
include P in
theorem actualSourceFirst3491(q b E R U d K:A.α)
 (hsrc:Static3229 A P q b E R)(hU:U≠A.zero)
 (hl:(M).length U=A.succ K)(hsolve:∀z,¬NumericBad A P E d z):
 ∃ans:Bool, ∃t Z Ck,
   Eval M (stepEnvI M q b K t A.zero A.zero) (stringsI M E Z U) (firstRecord ans)∧
   PowGraph A P (A.add K (twoA A)) d Ck∧leP A t Ck∧
   (if ans then NumericSat A P U else ¬NumericSat A P U):=by
 have hm:Check A P markCheckD (fun _=>U):=by
   rw [markCheck_exact A P,actual_marker_sem A P,actual_marked_nonzero A P];exact hU
 have h:(NumericTerminal A P true E U d∧NumericSat A P U)∨
       (NumericTerminal A P false E U d∧¬NumericSat A P U):=by
   by_contra hn
   exact hsolve U ⟨hm,hn⟩
 have exactDims (ans:Bool)(ht:NumericTerminal A P ans E U d):
   ∃t Z Ck,Eval M (stepEnvI M q b K t A.zero A.zero) (stringsI M E Z U) (firstRecord ans)∧
      PowGraph A P (A.add K (twoA A)) d Ck∧leP A t Ck:=by
   obtain ⟨q',b',n',t,Z,Ck,hrec,hPow,hbound⟩:=powerFirst3277 A P ans E U d ht
   have hg:=prefixFromTrace3269 A P q' b' n' t E Z U ((firstRecordExact3229 A P q' b' n' t E Z U ans).mp hrec).1
   obtain ⟨hq,hb⟩:=headerWidthUnique3229 A P q b q' b' E R Z hsrc hg.static
   have hn:K=n':=(C).inj _ _ (hl.symm.trans hg.lenF)
   subst q';subst b';subst n'
   exact ⟨t,Z,Ck,hrec,hPow,hbound⟩
 rcases h with ⟨hyes,hs⟩|⟨hno,hs⟩
 · obtain ⟨t,Z,Ck,hrec,hPow,hbound⟩:=exactDims true hyes
   exact ⟨true,t,Z,Ck,hrec,hPow,hbound,hs⟩
 · obtain ⟨t,Z,Ck,hrec,hPow,hbound⟩:=exactDims false hno
   exact ⟨false,t,Z,Ck,hrec,hPow,hbound,hs⟩

-- Last predecessor of genuine first terminal is always a live source
-- row, including arbitrary nonstandard terminal times.
include P in
theorem firstPredecessor3491(q b n t E Z U:A.α)(ans:Bool)
 (hrec:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M E Z U) (firstRecord ans)):
 ∃i,t=A.succ i ∧ ltP A i t ∧ PrefixGood3253 A P q b n t t E Z U ∧
   shapeI2997 M q b n t i Z ∧ stepI M q b n t i E Z U ∧
   (M).bit (stateAtI M q b n t t (if ans then q else A.succ q)) Z ∧
   LiveAt3261 A P q b n t Z i:=by
 obtain ⟨hvl,⟨hpos,hlive⟩,hf⟩:=(firstRecordExact3229 A P q b n t E Z U ans).mp hrec
 have hg:=prefixFromTrace3269 A P q b n t E Z U hvl
 obtain ⟨i,hi⟩:=hpos
 rw [zero_add A C] at hi
 have hlt:ltP A i t:=hi ▸ lt_self_succ A C i
 rw [scEq3005 A P] at hf
 exact ⟨i,hi.symm,hlt,hg,hg.shape i (lt_le A _ _ hlt),(dynStepExact M q b n t i E Z U).mp (hg.step i hlt),hf,hlive i hlt⟩

-- Destination relation on the actual source header rank R, even
-- when the genuine source firstRecord has its own rank prefix Z.
include P in
theorem lastDestination3491(q b n t E R Z U i r:A.α)(ans:Bool)
 (hsrc:Static3229 A P q b E R)
 (hrec:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M E Z U) (firstRecord ans))
 (hi:t=A.succ i)
 (hnext:nextStateI M q b n t i r E Z):
 destRel3229 A P q b E R r (if ans then q else A.succ q):=by
 obtain ⟨hv,_,hf⟩:=(firstRecordExact3229 A P q b n t E Z U ans).mp hrec
 have hg:=prefixFromTrace3269 A P q b n t E Z U hv
 obtain ⟨s,hs,hflag,hbits⟩:=hnext
 rw [scEq3005 A P] at hs hflag hf
 rw [←hi] at hflag
 have ha:leP A (if ans then q else A.succ q) (A.succ q):=by
   cases ans
   · exact le_refl A C _
   · exact lt_le A _ _ (lt_self_succ A C _)
 obtain ⟨z,hz,huniq⟩:=(hg.shape t (le_refl A C _)).1
 have hsa:s=(if ans then q else A.succ q):=((huniq s (by rw [scEq3005 A P];exact hs)).mp hflag).trans
   ((huniq _ (by rw [scEq3005 A P];exact ha)).mp hf).symm
 subst s
 have hRank:RankSame3237 A P R Z b (if ans then q else A.succ q):=
   (staticRankCopies3237 A P q b q b E R Z hsrc hg.static).2.2 _ ha
 exact ⟨ha,fun j hj=>(hbits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).trans (hRank j hj).symm⟩

#print axioms actualSourceFirst3491
#print axioms firstPredecessor3491
#print axioms lastDestination3491
end ATG.PAResearch.Z3491
