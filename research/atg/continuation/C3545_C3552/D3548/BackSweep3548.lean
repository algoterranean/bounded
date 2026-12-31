import Sweep3540
namespace ATG.PAResearch.D3548
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338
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
def BackRow3548(q b e W S a w0 w1 w2 w3 w4:A.α):Prop:=
 let r:=scanRowI M S a w0 w1 w2 w3 w4
 destRel3229 A P q b e W r S∧
 pairAtI M e (actionAtI M q b r (num M 1)) (M).one∧
 pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) (num M 1))) A.zero
def BackTable3548(q b e W S:A.α):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→w1=(M).one→
 BackRow3548 A P q b e W S a w0 w1 w2 w3 w4
include P in
theorem actualBackSelected3548(q b n T e W F i S old:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:BackTable3548 A P q b e W S)
 (hq:ltP A S q)(hi:ltP A i T)(ho:leP A old T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hh:(M).bit (headAtI M q b n T i (num M 1) old) W)
 (hc:pairAtI M W (cellAtI M q b n T i (num M 1) old) (M).one):
 ∃rid,workI M q b n T i rid e W∧
 pairAtI M e (actionAtI M q b rid (num M 1)) (M).one∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M 1))) A.zero∧
 (M).bit (stateAtI M q b n T (sc M i) S) W:=by
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 have hv:w1=(M).one:=actualReadMatch3540 A P q b n T i W (num M 1) old w1
   (numeralLt3532 A P 1 5 (by decide)) hShape ho hh hc hread.2.1
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hwr,hmv⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hv
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z S hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hwr,hmv,hzBit⟩
def backHeadD3548:DFormula:=.ex (dand (.eq (.add (.var 0) (.var 1)) (.var 2))
 (bitD (.var 8) (anyHeadT3540 (.var 3) (.var 4) (.var 5) (.var 6)
   (.add (.var 7) (.var 1)) (nTerm3101 1) (.var 0))))
def backDataD3548:DFormula:=.all (.imp (dlt (.var 0) (.var 10))
 (oneBitsD3346 (.var 8) (anyCellT3540 (.var 3) (.var 4) (.var 5) (.var 6)
    (.add (.var 7) (.var 1)) (nTerm3101 1) (.succ (.var 0)))))
def backCoreD3548:DFormula:=dand
 (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)))
 (dand backHeadD3548 (dand backDataD3548
  (dand (twoBitsD3346 (.var 7) (anyCellT3540 (.var 2) (.var 3) (.var 4) (.var 5)
   (.add (.var 6) (.var 0)) (nTerm3101 1) .zero))
   (twoBitsD3346 (.var 7) (anyCellT3540 (.var 2) (.var 3) (.var 4) (.var 5)
   (.add (.var 6) (.var 0)) (nTerm3101 1) (.succ (.var 9)))))))
def backD3548:DFormula:=.imp (dle (.var 0) (.var 1)) backCoreD3548
def backEnv3548(l q b n T start W S m:A.α):A.Env:=
 fun i=>if i=0 then l else if i=1 then q else if i=2 then b else if i=3 then n else if i=4 then T
 else if i=5 then start else if i=6 then W else if i=7 then S else m
def BackCore3548(k l q b n T start W S m:A.α):Prop:=
 (M).bit (stateAtI M q b n T (A.add start k) S) W∧
 (∃p,A.add p k=l∧(M).bit (headAtI M q b n T (A.add start k) (num M 1) p) W)∧
 (∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T (A.add start k) (num M 1) (A.succ p)))∧
 twoBits3346 A P W (cellAtI M q b n T (A.add start k) (num M 1) A.zero)∧
 twoBits3346 A P W (cellAtI M q b n T (A.add start k) (num M 1) (A.succ m))
include P in
theorem backExact3548(k l q b n T start W S m:A.α):
 feval E (Arithmetic.push k (backEnv3548 A l q b n T start W S m)) backD3548↔
 (leP A k l→BackCore3548 A P k l q b n T start W S m):=by
 unfold backD3548
 change (feval E _ (dle _ _)→feval E _ backCoreD3548)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold backCoreD3548 BackCore3548
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,stateTExact3346 A P,twoBitsExact3346 A P,twoBitsExact3346 A P,
     anyCellExact3540 A P,anyCellExact3540 A P,nTermEval3101 A P]
 apply and_congr Iff.rfl
 apply and_congr
 · unfold backHeadD3548
   change (∃p,feval E _ (dand _ _))↔_
   apply exists_congr
   intro p
   rw [Arithmetic.dand_eval,bitD_internal E H Q,anyHeadExact3540 A P,nTermEval3101 A P]
   rfl
 · apply and_congr _ Iff.rfl
   unfold backDataD3548
   change (∀p,feval E _ (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
   apply forall_congr'
   intro p
   rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,anyCellExact3540 A P,nTermEval3101 A P]
   rfl
include P in
theorem baseBackAdvance3548(k l q b n T start e W F S m:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:BackTable3548 A P q b e W S)
 (hq:ltP A S q)(hk:ltP A k l)(hTime:leP A (A.add start l) T)(hLM:leP A l m)(hSize:leP A (A.succ m) T)
 (h:BackCore3548 A P k l q b n T start W S m):BackCore3548 A P (A.succ k) l q b n T start W S m:=by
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
 have hCell:pairAtI M W (cellAtI M q b n T row (num M 1) p) (M).one:=by
   rw [hpre]
   exact (onePair3540 A P _ _).mpr (hData pre hprem)
 obtain ⟨rid,hw,hwr,hmv,hstate⟩:=actualBackSelected3548 A P q b n T e W F row S p hTrace hTable hq hi hp hst hh hCell
 have hpre':p=sc M pre:=by rw [scEq3005 A P];exact hpre
 obtain ⟨_,hh',hwr',hkeep⟩:=overwriteLeft3338 A P q b n T row rid e W (num M 1) p pre (M).one
   (numeralLt3532 A P 1 5 (by decide)) (hTrace.shape row (lt_le A _ _ hi)) hw hp hh hpre' hwr hmv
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
theorem actualBaseBack3548(l q b n T start e W F S m:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:BackTable3548 A P q b e W S)
 (hq:ltP A S q)(hTime:leP A (A.add start l) T)(hLM:leP A l m)(hSize:leP A (A.succ m) T)
 (hInit:BackCore3548 A P A.zero l q b n T start W S m):
 BackCore3548 A P l l q b n T start W S m:=by
 let ρ:=backEnv3548 A l q b n T start W S m
 have hb:feval E (Arithmetic.push A.zero ρ) backD3548:=(backExact3548 A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) backD3548):
   feval E (Arithmetic.push (A.succ k) ρ) backD3548:=by
   apply (backExact3548 A P _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k l:=(succ_le_lt A C _ _).mp hle
   exact baseBackAdvance3548 A P k l q b n T start e W F S m hTrace hTable hq hlt hTime hLM hSize
     ((backExact3548 A P _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 exact (backExact3548 A P _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C backD3548 ρ hb hs l) (le_refl A C _)
include P in
theorem baseBackAtLeft3548(l q b n T start W S m:A.α)
 (h:BackCore3548 A P l l q b n T start W S m):
 (M).bit (stateAtI M q b n T (A.add start l) S) W∧
 (M).bit (headAtI M q b n T (A.add start l) (num M 1) A.zero) W∧
 (∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T (A.add start l) (num M 1) (A.succ p)))∧
 twoBits3346 A P W (cellAtI M q b n T (A.add start l) (num M 1) A.zero)∧
 twoBits3346 A P W (cellAtI M q b n T (A.add start l) (num M 1) (A.succ m)):=by
 obtain ⟨hs,⟨p,he,hh⟩,hd,hl,hr⟩:=h
 have he':A.add l p=A.add l A.zero:=by rw [add_comm A C l p,he,(C).add0]
 have hzero:=add_cancel_left A C _ _ _ he'
 rw [hzero] at hh
 exact ⟨hs,hh,hd,hl,hr⟩
def BackExitRow3548(q b e W S D:A.α)(isPartial parity:Bool)(a w0 w1 w2 w3 w4:A.α):Prop:=
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 destRel3229 A P q b e W rid D∧
 pairAtI M e (actionAtI M q b rid (num M 1)) (num M 2)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M 1))) (num M 2)∧
 (isPartial=true→pairAtI M e (actionAtI M q b rid (srcLane3540 A P parity)) A.zero∧
  pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (srcLane3540 A P parity))) A.zero)
def BackExitTable3548(q b e W S D:A.α)(isPartial parity:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→w1=num M 2→
 BackExitRow3548 A P q b e W S D isPartial parity a w0 w1 w2 w3 w4
include P in
theorem readExact3548(q b n T i W j old v x:A.α)
 (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)(ho:leP A old T)
 (hHead:(M).bit (headAtI M q b n T i j old) W)
 (hCell:pairAtI M W (cellAtI M q b n T i j old) x)
 (hRead:∃p,leP A p T∧(M).bit (headAtI M q b n T i j p) W∧pairAtI M W (cellAtI M q b n T i j p) v):v=x:=by
 obtain ⟨p,hp,hpH,hpc⟩:=hRead
 obtain ⟨r,_,_,hr⟩:=(hs.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
 have he:p=old:=((hr p hp).mp hpH).trans ((hr old ho).mp hHead).symm
 subst p
 exact pairUnique3229 A P W _ _ _ hpc hCell
include P in
theorem actualBackExitSelected3548(q b n T e W F i S D:A.α)(isPartial parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:BackExitTable3548 A P q b e W S D isPartial parity)
 (hq:ltP A S q)(hi:ltP A i T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hh:(M).bit (headAtI M q b n T i (num M 1) A.zero) W)
 (hc:twoBits3346 A P W (cellAtI M q b n T i (num M 1) A.zero)):
 ∃rid,workI M q b n T i rid e W∧
 pairAtI M e (actionAtI M q b rid (num M 1)) (num M 2)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M 1))) (num M 2)∧
 (isPartial=true→pairAtI M e (actionAtI M q b rid (srcLane3540 A P parity)) A.zero∧
   pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (srcLane3540 A P parity))) A.zero)∧
 (M).bit (stateAtI M q b n T (sc M i) D) W:=by
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 have hv:w1=num M 2:=readExact3548 A P q b n T i W (num M 1) A.zero w1 (num M 2)
   (numeralLt3532 A P 1 5 (by decide)) hShape (zero_le A C _) hh (Or.inr (Or.inr ⟨rfl,hc.1,hc.2⟩)) hread.2.1
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hwr,hmv,hpartial⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hv
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z D hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hwr,hmv,hpartial,hzBit⟩
include P in
theorem actualBaseExit3548(q b n T e W F i S D:A.α)(isPartial parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:BackExitTable3548 A P q b e W S D isPartial parity)
 (hq:ltP A S q)(hi:ltP A i T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hh:(M).bit (headAtI M q b n T i (num M 1) A.zero) W)
 (hc:twoBits3346 A P W (cellAtI M q b n T i (num M 1) A.zero)):
 ∃rid,workI M q b n T i rid e W∧
 (M).bit (stateAtI M q b n T (sc M i) D) W∧
 (M).bit (headAtI M q b n T (sc M i) (num M 1) (sc M A.zero)) W∧
 twoBits3346 A P W (cellAtI M q b n T (sc M i) (num M 1) A.zero)∧
 (∀p,leP A p T→p≠A.zero→
  ((M).bit (cellAtI M q b n T i (num M 1) p) W↔(M).bit (cellAtI M q b n T (sc M i) (num M 1) p) W)∧
  ((M).bit (sc M (cellAtI M q b n T i (num M 1) p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) (num M 1) p)) W))∧
 (isPartial=true→pairAtI M e (actionAtI M q b rid (srcLane3540 A P parity)) A.zero∧
   pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (srcLane3540 A P parity))) A.zero):=by
 obtain ⟨rid,hw,hwr,hmv,hpartial,hstate⟩:=actualBackExitSelected3548 A P q b n T e W F i S D isPartial parity hTrace hTable hq hi hs hh hc
 obtain ⟨_,hh',hwr',hkeep⟩:=overwriteRight3338 A P q b n T i rid e W (num M 1) A.zero (num M 2)
   (numeralLt3532 A P 1 5 (by decide)) (hTrace.shape i (lt_le A _ _ hi)) hw (zero_le A C _) hh hwr hmv
 have hmarker:twoBits3346 A P W (cellAtI M q b n T (sc M i) (num M 1) A.zero):=by
   rcases hwr' with ⟨he,_,_⟩|⟨he,_,_⟩|⟨_,h0,h1⟩
   · exact False.elim ((digitSeparation3269 A P).2.1 he.symm)
   · exact False.elim ((digitSeparation3269 A P).2.2 he.symm)
   · exact ⟨h0,h1⟩
 exact ⟨rid,hw,hstate,hh',hmarker,hkeep,hpartial⟩
#print axioms baseBackAtLeft3548
#print axioms readExact3548
#print axioms actualBackExitSelected3548
#print axioms actualBaseExit3548
#print axioms actualBackSelected3548
#print axioms backExact3548
#print axioms baseBackAdvance3548
#print axioms actualBaseBack3548
end ATG.PAResearch.D3548
