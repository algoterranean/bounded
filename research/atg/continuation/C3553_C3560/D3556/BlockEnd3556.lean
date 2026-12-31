import RoundEnds3556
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
noncomputable def dstLane3556(parity:Bool):A.α:=srcLane3540 A P (!parity)
include P in
theorem dstLaneLegal3556(parity:Bool):ltP A (dstLane3556 A P parity) (num M 5):=srcLaneLegal3540 A P (!parity)
def EndBlockRow3556(q b e W S D:A.α)(full parity:Bool)(a w0 w1 w2 w3 w4:A.α):Prop:=
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 let dst:=dstLane3556 A P parity
 destRel3229 A P q b e W rid D∧
 pairAtI M e (actionAtI M q b rid (num M 1)) (if full then num M 2 else (M).one)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M 1))) A.zero∧
 pairAtI M e (actionAtI M q b rid dst) (if full then (M).one else num M 2)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) dst)) (if full then num M 2 else A.zero)
def EndBlockTable3556(q b e W S D:A.α)(full parity:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→
 (if full then w1=num M 2 else w1=(M).one∧(if parity then w2 else w0)=num M 2)→
 EndBlockRow3556 A P q b e W S D full parity a w0 w1 w2 w3 w4
include P in
theorem actualBlockEndSelected3556(q b n T e W F i S D oldB oldS:A.α)(full parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:EndBlockTable3556 A P q b e W S D full parity)
 (hq:ltP A S q)(hi:ltP A i T)(hoB:leP A oldB T)(hoS:leP A oldS T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hhB:(M).bit (headAtI M q b n T i (num M 1) oldB) W)
 (hcB:pairAtI M W (cellAtI M q b n T i (num M 1) oldB) (if full then num M 2 else (M).one))
 (hhS:(M).bit (headAtI M q b n T i (srcLane3540 A P parity) oldS) W)
 (hcS:full=false→ pairAtI M W (cellAtI M q b n T i (srcLane3540 A P parity) oldS) (num M 2)):
 ∃rid,workI M q b n T i rid e W∧
 pairAtI M e (actionAtI M q b rid (num M 1)) (if full then num M 2 else (M).one)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M 1))) A.zero∧
 pairAtI M e (actionAtI M q b rid (dstLane3556 A P parity)) (if full then (M).one else num M 2)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (dstLane3556 A P parity))) (if full then num M 2 else A.zero)∧
 (M).bit (stateAtI M q b n T (sc M i) D) W:=by
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 have hvB:=readExact3548 A P q b n T i W (num M 1) oldB w1 _ (numeralLt3532 A P 1 5 (by decide)) hShape hoB hhB hcB hread.2.1
 have hGuard:(if full then w1=num M 2 else w1=(M).one∧(if parity then w2 else w0)=num M 2):=by
   cases full
   · refine ⟨hvB,?_⟩
     cases parity
     · exact readExact3548 A P q b n T i W (num M 0) oldS w0 (num M 2) (numeralLt3532 A P 0 5 (by decide)) hShape hoS hhS (hcS rfl) hread.1
     · exact readExact3548 A P q b n T i W (num M 2) oldS w2 (num M 2) (numeralLt3532 A P 2 5 (by decide)) hShape hoS hhS (hcS rfl) hread.2.2.1
   · exact hvB
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hwrB,hmvB,hwrD,hmvD⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hGuard
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z D hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hwrB,hmvB,hwrD,hmvD,hzBit⟩
include P in
theorem actualBlockEnd3556(q b n T e W F i S D bp d oldS:A.α)(full parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:EndBlockTable3556 A P q b e W S D full parity)
 (hq:ltP A S q)(hi:ltP A i T)(hoB:leP A (A.succ bp) T)(hoD:leP A (A.succ d) T)(hoS:leP A oldS T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hhB:(M).bit (headAtI M q b n T i (num M 1) (A.succ bp)) W)
 (hcB:pairAtI M W (cellAtI M q b n T i (num M 1) (A.succ bp)) (if full then num M 2 else (M).one))
 (hhD:(M).bit (headAtI M q b n T i (dstLane3556 A P parity) (A.succ d)) W)
 (hhS:(M).bit (headAtI M q b n T i (srcLane3540 A P parity) oldS) W)
 (hcS:full=false→ pairAtI M W (cellAtI M q b n T i (srcLane3540 A P parity) oldS) (num M 2)):
 (M).bit (stateAtI M q b n T (sc M i) D) W∧
 (M).bit (headAtI M q b n T (sc M i) (num M 1) bp) W∧
 (∀p,leP A p T→
  ((M).bit (cellAtI M q b n T i (num M 1) p) W↔(M).bit (cellAtI M q b n T (sc M i) (num M 1) p) W)∧
  ((M).bit (sc M (cellAtI M q b n T i (num M 1) p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) (num M 1) p)) W))∧
 (M).bit (headAtI M q b n T (sc M i) (dstLane3556 A P parity) (if full then sc M (A.succ d) else d)) W∧
 pairAtI M W (cellAtI M q b n T (sc M i) (dstLane3556 A P parity) (A.succ d)) (if full then (M).one else num M 2)∧
 ∀p,leP A p T→p≠A.succ d→
 ((M).bit (cellAtI M q b n T i (dstLane3556 A P parity) p) W↔(M).bit (cellAtI M q b n T (sc M i) (dstLane3556 A P parity) p) W)∧
 ((M).bit (sc M (cellAtI M q b n T i (dstLane3556 A P parity) p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) (dstLane3556 A P parity) p)) W):=by
 obtain ⟨rid,hw,hwrB,hmvB,hwrD,hmvD,hst⟩:=actualBlockEndSelected3556 A P q b n T e W F i S D _ _ full parity hTrace hTable hq hi hoB hoS hs hhB hcB hhS hcS
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨_,hb,hcb,hkeepB⟩:=overwriteLeft3338 A P q b n T i rid e W (num M 1) (A.succ bp) bp _
   (numeralLt3532 A P 1 5 (by decide)) hShape hw hoB hhB (scEq3005 A P bp).symm hwrB hmvB
 refine ⟨hst,hb,?_,?_⟩
 · intro p hp
   by_cases he:p=A.succ bp
   · subst p
     exact pairBits3269 A P W W _ _ _ hcB hcb
   · exact hkeepB p hp he
 · cases full
   · obtain ⟨_,hd,hcd,hkeepD⟩:=overwriteLeft3338 A P q b n T i rid e W (dstLane3556 A P parity) (A.succ d) d (num M 2)
       (dstLaneLegal3556 A P parity) hShape hw hoD hhD (scEq3005 A P d).symm hwrD hmvD
     exact ⟨hd,hcd,hkeepD⟩
   · obtain ⟨_,hd,hcd,hkeepD⟩:=overwriteRight3338 A P q b n T i rid e W (dstLane3556 A P parity) (A.succ d) (M).one
       (dstLaneLegal3556 A P parity) hShape hw hoD hhD hwrD hmvD
     exact ⟨hd,hcd,hkeepD⟩
#print axioms dstLaneLegal3556
#print axioms actualBlockEndSelected3556
#print axioms actualBlockEnd3556
end ATG.PAResearch.D3556
