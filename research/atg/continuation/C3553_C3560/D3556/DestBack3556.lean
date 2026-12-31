import BlockEnd3556
namespace ATG.PAResearch.D3556
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
include P in
theorem dstLaneNum3556(parity:Bool):dstLane3556 A P parity=num M (if parity then 0 else 2):=by
 cases parity <;> rfl
def DestBackRow3556(q b e W S:A.α)(parity:Bool)(a w0 w1 w2 w3 w4:A.α):Prop:=
 let r:=scanRowI M S a w0 w1 w2 w3 w4
 destRel3229 A P q b e W r S∧
 pairAtI M e (actionAtI M q b r (dstLane3556 A P parity)) (M).one∧
 pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) (dstLane3556 A P parity))) A.zero
def DestBackTable3556(q b e W S:A.α)(parity:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→(if parity then w0 else w2)=(M).one→
 DestBackRow3556 A P q b e W S parity a w0 w1 w2 w3 w4
include P in
theorem actualDestBackSelected3556(q b n T e W F i S old:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:DestBackTable3556 A P q b e W S parity)
 (hq:ltP A S q)(hi:ltP A i T)(ho:leP A old T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hh:(M).bit (headAtI M q b n T i (dstLane3556 A P parity) old) W)
 (hc:pairAtI M W (cellAtI M q b n T i (dstLane3556 A P parity) old) (M).one):
 ∃rid,workI M q b n T i rid e W∧
 pairAtI M e (actionAtI M q b rid (dstLane3556 A P parity)) (M).one∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (dstLane3556 A P parity))) A.zero∧
 (M).bit (stateAtI M q b n T (sc M i) S) W:=by
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 have hv:(if parity then w0 else w2)=(M).one:=by
   cases parity
   · exact actualReadMatch3540 A P q b n T i W (num M 2) old w2
       (numeralLt3532 A P 2 5 (by decide)) hShape ho hh hc hread.2.2.1
   · exact actualReadMatch3540 A P q b n T i W (num M 0) old w0
       (numeralLt3532 A P 0 5 (by decide)) hShape ho hh hc hread.1
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hwr,hmv⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hv
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z S hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hwr,hmv,hzBit⟩
def destBackHeadD3556(parity:Bool):DFormula:=.ex (dand (.eq (.add (.var 0) (.var 1)) (.var 2))
 (bitD (.var 8) (anyHeadT3540 (.var 3) (.var 4) (.var 5) (.var 6)
   (.add (.var 7) (.var 1)) (nTerm3101 (if parity then 0 else 2)) (.var 0))))
def destBackDataD3556(parity:Bool):DFormula:=.all (.imp (dlt (.var 0) (.var 10))
 (oneBitsD3346 (.var 8) (anyCellT3540 (.var 3) (.var 4) (.var 5) (.var 6)
    (.add (.var 7) (.var 1)) (nTerm3101 (if parity then 0 else 2)) (.succ (.var 0)))))
def destBackCoreD3556(parity:Bool):DFormula:=dand
 (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)))
 (dand (destBackHeadD3556 parity) (dand (destBackDataD3556 parity)
  (dand (twoBitsD3346 (.var 7) (anyCellT3540 (.var 2) (.var 3) (.var 4) (.var 5)
   (.add (.var 6) (.var 0)) (nTerm3101 (if parity then 0 else 2)) .zero))
   (twoBitsD3346 (.var 7) (anyCellT3540 (.var 2) (.var 3) (.var 4) (.var 5)
   (.add (.var 6) (.var 0)) (nTerm3101 (if parity then 0 else 2)) (.succ (.var 9)))))))
def destBackD3556(parity:Bool):DFormula:=.imp (dle (.var 0) (.var 1)) (destBackCoreD3556 parity)
def destBackEnv3556(l q b n T start W S m:A.α):A.Env:=
 fun i=>if i=0 then l else if i=1 then q else if i=2 then b else if i=3 then n else if i=4 then T
 else if i=5 then start else if i=6 then W else if i=7 then S else m
def DestBackCore3556(k l q b n T start W S m:A.α)(parity:Bool):Prop:=
 (M).bit (stateAtI M q b n T (A.add start k) S) W∧
 (∃p,A.add p k=l∧(M).bit (headAtI M q b n T (A.add start k) (dstLane3556 A P parity) p) W)∧
 (∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T (A.add start k) (dstLane3556 A P parity) (A.succ p)))∧
 twoBits3346 A P W (cellAtI M q b n T (A.add start k) (dstLane3556 A P parity) A.zero)∧
 twoBits3346 A P W (cellAtI M q b n T (A.add start k) (dstLane3556 A P parity) (A.succ m))
include P in
theorem destBackExact3556(k l q b n T start W S m:A.α)(parity:Bool):
 feval E (Arithmetic.push k (destBackEnv3556 A l q b n T start W S m)) (destBackD3556 parity)↔
 (leP A k l→DestBackCore3556 A P k l q b n T start W S m parity):=by
 unfold destBackD3556
 change (feval E _ (dle _ _)→feval E _ (destBackCoreD3556 parity))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold destBackCoreD3556 DestBackCore3556
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,stateTExact3346 A P,twoBitsExact3346 A P,twoBitsExact3346 A P,
     anyCellExact3540 A P,anyCellExact3540 A P,nTermEval3101 A P,←dstLaneNum3556 A P parity]
 apply and_congr Iff.rfl
 apply and_congr
 · unfold destBackHeadD3556
   change (∃p,feval E _ (dand _ _))↔_
   apply exists_congr
   intro p
   rw [Arithmetic.dand_eval,bitD_internal E H Q,anyHeadExact3540 A P,nTermEval3101 A P,←dstLaneNum3556 A P parity]
   rfl
 · apply and_congr _ Iff.rfl
   unfold destBackDataD3556
   change (∀p,feval E _ (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
   apply forall_congr'
   intro p
   rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,anyCellExact3540 A P,nTermEval3101 A P,←dstLaneNum3556 A P parity]
   rfl
include P in
theorem destBackAdvance3556(k l q b n T start e W F S m:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:DestBackTable3556 A P q b e W S parity)
 (hq:ltP A S q)(hk:ltP A k l)(hTime:leP A (A.add start l) T)(hLM:leP A l m)(hSize:leP A (A.succ m) T)
 (h:DestBackCore3556 A P k l q b n T start W S m parity):DestBackCore3556 A P (A.succ k) l q b n T start W S m parity:=by
 let row:=A.add start k
 have hi:ltP A row T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hk) hTime
 obtain ⟨hst,⟨p,he,hh⟩,hData,hMarker,hRight⟩:=h
 have hpl:leP A p l:=⟨k,he⟩
 have hmT:leP A m T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize
 have hp:leP A p T:=le_trans A C _ _ _ hpl (le_trans A C _ _ _ hLM hmT)
 have hpne:p≠A.zero:=by
   intro heq;rw [heq,zero_add A C] at he
   rw [he] at hk
   exact lt_not_le A C _ _ hk (le_refl A C _)
 obtain ⟨pre,hpre⟩:= (zero_or_succ A C p).resolve_left hpne
 have hprel:ltP A pre l:=(succ_le_lt A C _ _).mp (hpre ▸ hpl)
 have hprem:ltP A pre m:=lt_le_trans A C _ _ _ hprel hLM
 have hCell:pairAtI M W (cellAtI M q b n T row (dstLane3556 A P parity) p) (M).one:=by
   rw [hpre]
   exact (onePair3540 A P _ _).mpr (hData pre hprem)
 obtain ⟨rid,hw,hwr,hmv,hstate⟩:=actualDestBackSelected3556 A P q b n T e W F row S p parity hTrace hTable hq hi hp hst hh hCell
 have hpre':p=sc M pre:=by rw [scEq3005 A P];exact hpre
 obtain ⟨_,hh',hwr',hkeep⟩:=overwriteLeft3338 A P q b n T row rid e W (dstLane3556 A P parity) p pre (M).one
   (dstLaneLegal3556 A P parity) (hTrace.shape row (lt_le A _ _ hi)) hw hp hh hpre' hwr hmv
 have hrow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
 rw [hrow] at hh' hwr' hkeep hstate
 have hsum:A.add pre (A.succ k)=l:=by
   rw [(C).addS,←succ_add A C,←hpre,he]
 refine ⟨hstate,⟨pre,hsum,hh'⟩,?_,?_,?_⟩
 · intro x hx
   have hxt:leP A (A.succ x) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hx) hmT
   by_cases hx':A.succ x=p
   · rw [hx']
     exact (onePair3540 A P _ _).mp hwr'
   · obtain ⟨h0,h1⟩:=hkeep _ hxt hx'
     exact ⟨fun hb=>(hData x hx).1 (h0.mpr hb),h1.mp (hData x hx).2⟩
 · obtain ⟨h0,h1⟩:=hkeep A.zero (zero_le A C _) (Ne.symm hpne)
   exact ⟨h0.mp hMarker.1,fun hb=>hMarker.2 (h1.mpr hb)⟩
 · have hne:A.succ m≠p:=by
     intro hh;exact lt_not_le A C _ _ (lt_self_succ A C m) (hh.symm ▸ le_trans A C _ _ _ hpl hLM)
   obtain ⟨h0,h1⟩:=hkeep _ hSize hne
   exact ⟨h0.mp hRight.1,fun hb=>hRight.2 (h1.mpr hb)⟩
include P in
theorem actualDestBack3556(l q b n T start e W F S m:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:DestBackTable3556 A P q b e W S parity)
 (hq:ltP A S q)(hTime:leP A (A.add start l) T)(hLM:leP A l m)(hSize:leP A (A.succ m) T)
 (hInit:DestBackCore3556 A P A.zero l q b n T start W S m parity):
 DestBackCore3556 A P l l q b n T start W S m parity:=by
 let ρ:=destBackEnv3556 A l q b n T start W S m
 have hb:feval E (Arithmetic.push A.zero ρ) (destBackD3556 parity):=(destBackExact3556 A P _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (destBackD3556 parity)):
   feval E (Arithmetic.push (A.succ k) ρ) (destBackD3556 parity):=by
   apply (destBackExact3556 A P _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k l:=(succ_le_lt A C _ _).mp hle
   exact destBackAdvance3556 A P k l q b n T start e W F S m parity hTrace hTable hq hlt hTime hLM hSize
     ((destBackExact3556 A P _ _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 exact (destBackExact3556 A P _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (destBackD3556 parity) ρ hb hs l) (le_refl A C _)
include P in
theorem destBackAtLeft3556(l q b n T start W S m:A.α)(parity:Bool)
 (h:DestBackCore3556 A P l l q b n T start W S m parity):
 (M).bit (stateAtI M q b n T (A.add start l) S) W∧
 (M).bit (headAtI M q b n T (A.add start l) (dstLane3556 A P parity) A.zero) W∧
 (∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T (A.add start l) (dstLane3556 A P parity) (A.succ p)))∧
 twoBits3346 A P W (cellAtI M q b n T (A.add start l) (dstLane3556 A P parity) A.zero)∧
 twoBits3346 A P W (cellAtI M q b n T (A.add start l) (dstLane3556 A P parity) (A.succ m)):=by
 obtain ⟨hs,⟨p,he,hh⟩,hd,hl,hr⟩:=h
 have he':A.add l p=A.add l A.zero:=by rw [add_comm A C l p,he,(C).add0]
 have hzero:=add_cancel_left A C _ _ _ he'
 rw [hzero] at hh
 exact ⟨hs,hh,hd,hl,hr⟩

#print axioms dstLaneNum3556
#print axioms actualDestBackSelected3556
#print axioms destBackExact3556
#print axioms destBackAdvance3556
#print axioms actualDestBack3556
#print axioms destBackAtLeft3556
end ATG.PAResearch.D3556
