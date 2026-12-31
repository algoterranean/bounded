import DestBack3556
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
def DestExitRow3556(q b e W S D:A.α)(parity:Bool)(a w0 w1 w2 w3 w4:A.α):Prop:=
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 let u:=dstLane3556 A P parity
 destRel3229 A P q b e W rid D∧
 pairAtI M e (actionAtI M q b rid u) (num M 2)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) u)) (num M 2)
def DestExitTable3556(q b e W S D:A.α)(parity:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→
 (if parity then w0 else w2)=num M 2→ DestExitRow3556 A P q b e W S D parity a w0 w1 w2 w3 w4
include P in
theorem actualDestExitSelected3556(q b n T e W F i S D:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:DestExitTable3556 A P q b e W S D parity)
 (hq:ltP A S q)(hi:ltP A i T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hh:(M).bit (headAtI M q b n T i (dstLane3556 A P parity) A.zero) W)
 (hc:twoBits3346 A P W (cellAtI M q b n T i (dstLane3556 A P parity) A.zero)):
 ∃rid,workI M q b n T i rid e W∧
 pairAtI M e (actionAtI M q b rid (dstLane3556 A P parity)) (num M 2)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (dstLane3556 A P parity))) (num M 2)∧
 (M).bit (stateAtI M q b n T (sc M i) D) W:=by
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 have hv:(if parity then w0 else w2)=num M 2:=by
   cases parity
   · exact readExact3548 A P q b n T i W (num M 2) A.zero w2 (num M 2) (numeralLt3532 A P 2 5 (by decide))
       hShape (zero_le A C _) hh (Or.inr (Or.inr ⟨rfl,hc.1,hc.2⟩)) hread.2.2.1
   · exact readExact3548 A P q b n T i W (num M 0) A.zero w0 (num M 2) (numeralLt3532 A P 0 5 (by decide))
       hShape (zero_le A C _) hh (Or.inr (Or.inr ⟨rfl,hc.1,hc.2⟩)) hread.1
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hwr,hmv⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hv
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z D hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hwr,hmv,hzBit⟩
include P in
theorem actualDestExit3556(q b n T e W F i S D:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:DestExitTable3556 A P q b e W S D parity)
 (hq:ltP A S q)(hi:ltP A i T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hh:(M).bit (headAtI M q b n T i (dstLane3556 A P parity) A.zero) W)
 (hc:twoBits3346 A P W (cellAtI M q b n T i (dstLane3556 A P parity) A.zero)):
 (M).bit (stateAtI M q b n T (sc M i) D) W∧
 (M).bit (headAtI M q b n T (sc M i) (dstLane3556 A P parity) (sc M A.zero)) W∧
 ∀p,leP A p T→
 ((M).bit (cellAtI M q b n T i (dstLane3556 A P parity) p) W↔(M).bit (cellAtI M q b n T (sc M i) (dstLane3556 A P parity) p) W)∧
 ((M).bit (sc M (cellAtI M q b n T i (dstLane3556 A P parity) p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) (dstLane3556 A P parity) p)) W):=by
 obtain ⟨rid,hw,hwr,hmv,hst⟩:=actualDestExitSelected3556 A P q b n T e W F i S D parity hTrace hTable hq hi hs hh hc
 obtain ⟨_,hh',hw',hk⟩:=overwriteRight3338 A P q b n T i rid e W (dstLane3556 A P parity) A.zero (num M 2)
   (dstLaneLegal3556 A P parity) (hTrace.shape i (lt_le A _ _ hi)) hw (zero_le A C _) hh hwr hmv
 refine ⟨hst,hh',?_⟩
 intro p hp
 by_cases he:p=A.zero
 · subst p
   exact pairBits3269 A P W W _ _ _ (Or.inr (Or.inr ⟨rfl,hc.1,hc.2⟩)) hw'
 · exact hk p hp he
include P in
theorem actualFullDestBack3556(q b n T start e W F S D m:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hBack:DestBackTable3556 A P q b e W S parity)
 (hExit:DestExitTable3556 A P q b e W S D parity)(hq:ltP A S q)
 (hTime:ltP A (A.add start m) T)(hSize:leP A (A.succ m) T)
 (hInit:DestBackCore3556 A P A.zero m q b n T start W S m parity):
 (M).bit (stateAtI M q b n T (sc M (A.add start m)) D) W∧
 (M).bit (headAtI M q b n T (sc M (A.add start m)) (dstLane3556 A P parity) (sc M A.zero)) W∧
 (∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T (sc M (A.add start m)) (dstLane3556 A P parity) (A.succ p)))∧
 twoBits3346 A P W (cellAtI M q b n T (sc M (A.add start m)) (dstLane3556 A P parity) A.zero)∧
 twoBits3346 A P W (cellAtI M q b n T (sc M (A.add start m)) (dstLane3556 A P parity) (A.succ m)):=by
 have hback:=actualDestBack3556 A P m q b n T start e W F S m parity hTrace hBack hq (lt_le A _ _ hTime) (le_refl A C _) hSize hInit
 obtain ⟨hs,hh,hOne,hLeft,hRight⟩:=destBackAtLeft3556 A P m q b n T start W S m parity hback
 obtain ⟨hst,hh',hkeep⟩:=actualDestExit3556 A P q b n T e W F (A.add start m) S D parity hTrace hExit hq hTime hs hh hLeft
 refine ⟨hst,hh',?_,?_,?_⟩
 · intro p hp
   have hp':leP A (A.succ p) T:=le_trans A C _ _ _
      ((succ_le_lt A C _ _).mpr hp) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize)
   obtain ⟨h0,h1⟩:=hkeep _ hp'
   exact ⟨fun hb=>(hOne p hp).1 (h0.mpr hb),h1.mp (hOne p hp).2⟩
 · obtain ⟨h0,h1⟩:=hkeep A.zero (zero_le A C _)
   exact ⟨h0.mp hLeft.1,fun hb=>hLeft.2 (h1.mpr hb)⟩
 · obtain ⟨h0,h1⟩:=hkeep _ hSize
   exact ⟨h0.mp hRight.1,fun hb=>hRight.2 (h1.mpr hb)⟩
#print axioms actualDestExitSelected3556
#print axioms actualDestExit3556
#print axioms actualFullDestBack3556
end ATG.PAResearch.D3556
