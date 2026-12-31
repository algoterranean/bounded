import SignedCutoff3628
namespace ATG.PAResearch.D3604
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588 ATG.PAResearch.D3596
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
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

-- Legal actual row for the preparation controller. The static guard is the
-- scanned stage-tape trit; every action is a literal physical row bit.
noncomputable def prepState3636(p:Nat):A.α:=globalCut3532 A P (num M p)
include P in
theorem prepLive3636(h:A.α)(p:Nat)(hp:p<12):
 ltP A (prepState3636 A P p) (globalQ3532 A P h):=by
 apply (globalCutRange3532 A P h _ _).2
 unfold cutQ3532 cutMid3532
 exact lt_le_trans A C _ _ _ (numeralLt3532 A P p 12 hp) (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _))

def PrepTable3636(q b e W S D value:A.α)(wr:Option A.α)(mv0 mv4:A.α):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→w4=value→
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 destRel3229 A P q b e W rid D∧
 pairAtI M e (actionAtI M q b rid (num M 5)) (M).one∧
 (∀u:Nat,u<5→
   pairAtI M e (actionAtI M q b rid (num M u))
    (if u=0 then wr.getD w0 else scanLane3564 u w0 w1 w2 w3 w4)∧
   pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M u)))
    (if u=0 then mv0 else if u=4 then mv4 else (M).one))

-- Selected row, exact lane scans and all actions in the existing physical W.
include P in
theorem actualPrepSelected3636(q b n T e W F i S D value old4 ip:A.α)(wr:Option A.α)(mv0 mv4:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:PrepTable3636 A P q b e W S D value wr mv0 mv4)
 (hq:ltP A S q)(hi:ltP A i T)(h4:leP A old4 T)(hip:leP A ip (sc M n))
 (hs:(M).bit (stateAtI M q b n T i S) W)(hI:(M).bit (inputAtI M q b n T i ip) W)
 (hh4:(M).bit (headAtI M q b n T i (num M 4) old4) W)
 (hc:pairAtI M W (cellAtI M q b n T i (num M 4) old4) value):
 ∃rid w0 w1 w2 w3,workI M q b n T i rid e W∧
 (M).bit (stateAtI M q b n T (sc M i) D) W∧(M).bit (inputAtI M q b n T (sc M i) ip) W∧
 ∀u:Nat,u<5→
   readI M q b n T i (num M u) (scanLane3564 u w0 w1 w2 w3 value) W∧
   pairAtI M e (actionAtI M q b rid (num M u))
     (if u=0 then wr.getD w0 else scanLane3564 u w0 w1 w2 w3 value)∧
   pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M u)))
     (if u=0 then mv0 else if u=4 then mv4 else (M).one):=by
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip',hip',hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 obtain ⟨_,_,hIpU⟩:=hShape.2.1
 have heIp:ip'=ip:=((hIpU ip' hip').mp hib).trans ((hIpU ip hip).mp hI).symm
 subst ip'
 have hv:w4=value:=readExact3548 A P q b n T i W (num M 4) old4 w4 value (numeralLt3532 A P 4 5 (by decide)) hShape h4 hh4 hc hread.2.2.2.2
 subst w4
 let rid:=scanRowI M S a w0 w1 w2 w3 value
 obtain ⟨hDest,him,hAct⟩:=hTable a w0 w1 w2 w3 value ha hw0 hw1 hw2 hw3 hw4 rfl
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 value hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z D hTrace.static hTrace.static hr hActual hDest
 subst z
 refine ⟨rid,w0,w1,w2,w3,hwork,hzBit,actualEchoInput3564 A P q b n T i rid ip e W hni him,?_⟩
 intro u hu
 exact ⟨readLane3564 A P q b n T i W w0 w1 w2 w3 value u hu hread.1 hread.2.1 hread.2.2.1 hread.2.2.2.1 hread.2.2.2.2,hAct u hu⟩
#print axioms prepLive3636
#print axioms actualPrepSelected3636

-- Preserve the actual scanned trit on a stationary lane.
include P in
theorem prepEchoStay3636(q b n T i rid e W old val:A.α)(u:Nat)(hu:u<5)
 (hs:shapeI2997 M q b n T i W)(hw:workI M q b n T i rid e W)
 (ho:leP A old T)(hh:(M).bit (headAtI M q b n T i (num M u) old) W)
 (hRead:readI M q b n T i (num M u) val W)
 (hwr:pairAtI M e (actionAtI M q b rid (num M u)) val)
 (hmv:pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M u))) (M).one):
 (M).bit (headAtI M q b n T (sc M i) (num M u) old) W∧
 RowCells3572 A P q b n T i (sc M i) W (num M u):=by
 obtain ⟨r,hr,hrH,hrCell⟩:=hRead
 have hj:=numeralLt3532 A P u 5 hu
 obtain ⟨h0,_,_,hU⟩:=(hs.2.2 (num M u) (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
 have he:r=old:=((hU r hr).mp hrH).trans ((hU old ho).mp hh).symm
 subst r
 exact actualEchoLane3564 A P q b n T i rid e W (num M u) old val hj hs hw ho hh hrCell hwr hmv

-- Preserve the actual scanned trit while moving the stage tape left.
include P in
theorem prepEchoLeft3636(q b n T i rid e W old pre val:A.α)(u:Nat)(hu:u<5)
 (hs:shapeI2997 M q b n T i W)(hw:workI M q b n T i rid e W)
 (ho:leP A old T)(hh:(M).bit (headAtI M q b n T i (num M u) old) W)
 (hpre:old=sc M pre)
 (hc:pairAtI M W (cellAtI M q b n T i (num M u) old) val)
 (hwr:pairAtI M e (actionAtI M q b rid (num M u)) val)
 (hmv:pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M u))) A.zero):
 leP A pre T∧(M).bit (headAtI M q b n T (sc M i) (num M u) pre) W∧
 RowCells3572 A P q b n T i (sc M i) W (num M u):=by
 obtain ⟨hb,hh',hc',hk⟩:=overwriteLeft3338 A P q b n T i rid e W (num M u) old pre val (numeralLt3532 A P u 5 hu) hs hw ho hh hpre hwr hmv
 refine ⟨hb,hh',?_⟩
 intro p hp
 by_cases he:p=old
 · subst p;exact pairBits3269 A P W W _ _ _ hc hc'
 · exact hk p hp he
#print axioms prepEchoStay3636
#print axioms prepEchoLeft3636

def PrepQuiet3636(q b n T i W:A.α):Prop:=
 ∀u:Nat,0<u→u<4→(M).bit (headAtI M q b n T i (num M u) A.zero) W∧
 ∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T i (num M u) p)

-- One actual copy transition: source stage moves left without writing
-- anything different; scratch0 appends a specified trit and moves right.
include P in
theorem actualPrepCopy3636(q b n T e W F i S D value wr old0 old4 pre4 ip:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:PrepTable3636 A P q b e W S D value (some wr) (num M 2) A.zero)
 (hq:ltP A S q)(hi:ltP A i T)(h0:leP A old0 T)(h4:leP A old4 T)(hip:leP A ip (sc M n))
 (hs:(M).bit (stateAtI M q b n T i S) W)(hI:(M).bit (inputAtI M q b n T i ip) W)
 (hh0:(M).bit (headAtI M q b n T i (num M 0) old0) W)
 (hh4:(M).bit (headAtI M q b n T i (num M 4) old4) W)
 (hPre:old4=sc M pre4)
 (hc:pairAtI M W (cellAtI M q b n T i (num M 4) old4) value)
 (hQuiet:PrepQuiet3636 A P q b n T i W):
 (M).bit (stateAtI M q b n T (sc M i) D) W∧(M).bit (inputAtI M q b n T (sc M i) ip) W∧
 (M).bit (headAtI M q b n T (sc M i) (num M 0) (sc M old0)) W∧
 pairAtI M W (cellAtI M q b n T (sc M i) (num M 0) old0) wr∧
 (∀p,leP A p T→p≠old0→
   ((M).bit (cellAtI M q b n T i (num M 0) p) W↔(M).bit (cellAtI M q b n T (sc M i) (num M 0) p) W)∧
   ((M).bit (sc M (cellAtI M q b n T i (num M 0) p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) (num M 0) p)) W))∧
 (M).bit (headAtI M q b n T (sc M i) (num M 4) pre4) W∧
 RowCells3572 A P q b n T i (sc M i) W (num M 4)∧
 PrepQuiet3636 A P q b n T (sc M i) W:=by
 obtain ⟨rid,w0,w1,w2,w3,hw,hs',hI',hAct⟩:=actualPrepSelected3636 A P q b n T e W F i S D value old4 ip (some wr) (num M 2) A.zero hTrace hTable hq hi h4 hip hs hI hh4 hc
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨_,hwr0,hmv0⟩:=hAct 0 (by decide)
 obtain ⟨_,h0',hc',hk⟩:=overwriteRight3338 A P q b n T i rid e W (num M 0) old0 wr (numeralLt3532 A P 0 5 (by decide)) hShape hw h0 hh0 hwr0 hmv0
 obtain ⟨_,hwr4,hmv4⟩:=hAct 4 (by decide)
 obtain ⟨_,h4',hCells⟩:=prepEchoLeft3636 A P q b n T i rid e W old4 pre4 value 4 (by decide) hShape hw h4 hh4 hPre hc hwr4 hmv4
 refine ⟨hs',hI',h0',hc',hk,h4',hCells,?_⟩
 intro u hu hu4
 have hu5:u<5:=by omega
 obtain ⟨hh,hz⟩:=hQuiet u hu hu4
 obtain ⟨hr,hwr,hmv⟩:=hAct u hu5
 have hn0:u≠0:=by omega
 have hn4:u≠4:=by omega
 rw [if_neg hn0] at hwr
 rw [if_neg hn0,if_neg hn4] at hmv
 obtain ⟨hh',hc⟩:=prepEchoStay3636 A P q b n T i rid e W A.zero (scanLane3564 u w0 w1 w2 w3 value) u hu5 hShape hw (zero_le A C _) hh hr hwr hmv
 exact ⟨hh',fun p hp=>rowZero3588 A P q b n T i (sc M i) W (num M u) p hp hc (hz p hp)⟩
#print axioms actualPrepCopy3636

-- Skip transition after writing the initial left delimiter: scratch0 and
-- other scratch lanes remain unchanged, stage moves left (or stays).
include P in
theorem actualPrepSkip3636(q b n T e W F i S D value mv old0 old4 ip:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:PrepTable3636 A P q b e W S D value none (M).one mv)
 (hq:ltP A S q)(hi:ltP A i T)(h0:leP A old0 T)(h4:leP A old4 T)(hip:leP A ip (sc M n))
 (hs:(M).bit (stateAtI M q b n T i S) W)(hI:(M).bit (inputAtI M q b n T i ip) W)
 (hh0:(M).bit (headAtI M q b n T i (num M 0) old0) W)
 (hh4:(M).bit (headAtI M q b n T i (num M 4) old4) W)
 (hc:pairAtI M W (cellAtI M q b n T i (num M 4) old4) value)
 (hQuiet:PrepQuiet3636 A P q b n T i W):
 (M).bit (stateAtI M q b n T (sc M i) D) W∧(M).bit (inputAtI M q b n T (sc M i) ip) W∧
 (M).bit (headAtI M q b n T (sc M i) (num M 0) old0) W∧RowCells3572 A P q b n T i (sc M i) W (num M 0)∧
 (∃new,leP A new T∧(M).bit (headAtI M q b n T (sc M i) (num M 4) new) W∧moveI M old4 new mv)∧
 RowCells3572 A P q b n T i (sc M i) W (num M 4)∧PrepQuiet3636 A P q b n T (sc M i) W:=by
 obtain ⟨rid,w0,w1,w2,w3,hw,hs',hI',hAct⟩:=actualPrepSelected3636 A P q b n T e W F i S D value old4 ip none (M).one mv hTrace hTable hq hi h4 hip hs hI hh4 hc
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨hr0,hwr0,hmv0⟩:=hAct 0 (by decide)
 obtain ⟨hh0',hc0⟩:=prepEchoStay3636 A P q b n T i rid e W old0 w0 0 (by decide) hShape hw h0 hh0 hr0 hwr0 hmv0
 obtain ⟨_,hwr4,hmv4⟩:=hAct 4 (by decide)
 obtain ⟨new,hnew,hh4',hm,hKeep⟩:=chosenWork3330 A P q b n T i rid e W (num M 4) old4 value mv (numeralLt3532 A P 4 5 (by decide)) hShape hw h4 hh4 hwr4 hmv4
 have hCells:RowCells3572 A P q b n T i (sc M i) W (num M 4):=by
   intro p hp
   by_cases he:p=old4
   · subst p;exact pairBits3269 A P W W _ _ _ hc ((hKeep old4 hp).1 rfl)
   · exact (hKeep p hp).2 he
 refine ⟨hs',hI',hh0',hc0,⟨new,hnew,hh4',hm⟩,hCells,?_⟩
 intro u hu hu4
 have hu5:u<5:=by omega
 obtain ⟨hh,hz⟩:=hQuiet u hu hu4
 obtain ⟨hr,hwr,hmv⟩:=hAct u hu5
 have hn0:u≠0:=by omega
 have hn4:u≠4:=by omega
 rw [if_neg hn0] at hwr
 rw [if_neg hn0,if_neg hn4] at hmv
 obtain ⟨hh',hc⟩:=prepEchoStay3636 A P q b n T i rid e W A.zero (scanLane3564 u w0 w1 w2 w3 value) u hu5 hShape hw (zero_le A C _) hh hr hwr hmv
 exact ⟨hh',fun p hp=>rowZero3588 A P q b n T i (sc M i) W (num M u) p hp hc (hz p hp)⟩
#print axioms actualPrepSkip3636
end ATG.PAResearch.D3604
