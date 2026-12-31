import WidthStable3394
namespace ATG.PAResearch.L3402
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 4

-- Exact standard serialized rows for a selected stage tape trit.
-- The other four work scans and input symbol are universally finite.
def StdCapRow3402(raw:List Bool)(q b s tr dst wr mv:Nat):Prop:=
  ∀a w0 w1 w2 w3:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→
    let r:=stdScan3362 s a w0 w1 w2 w3 tr
    beValue (stdDest3362 raw q b r)=dst∧
    StdPair3362 raw (stdAction3362 q b r 4) wr∧
    StdPair3362 raw (stdAction3362 q b r 10) mv∧
    StdPair3362 raw (stdAction3362 q b r 5) 1

include P in
theorem capLive3402(raw:List Bool)(q b s tr dst wr mv:Nat)(hs:s<q)(hd:dst≤q+1)
    (n T i h W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
    (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i (sc M n)) W)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J h) W)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) (num M tr))
    (hTable:StdCapRow3402 raw q b s tr dst wr mv):
    let q':=num M q
    let b':=num M b
    let e:=embedWord2973 A raw
    ∃r,workI M q' b' n T i r e W∧
      pairAtI M e (actionAtI M q' b' r J) (num M wr)∧
      pairAtI M e (actionAtI M q' b' r ((M).add (sc M (num M 5)) J)) (num M mv)∧
      (M).bit (stateAtI M q' b' n T (sc M i) (num M dst)) W∧
      (M).bit (inputAtI M q' b' n T (sc M i) (sc M n)) W:=by
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  let S:=num M s
  have hSL:ltP A S q':=numLt3362 A P s q hs
  have hShape:=hTrace.shape i (lt_le A _ _ hi)
  obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
  obtain ⟨p,_,hstU⟩:=hShape.1
  have hsB:leP A S (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hSL) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hSt).symm
  subst st
  obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hSL)
  obtain ⟨p,_,hIpU⟩:=hShape.2.1
  have hipEq:ip=sc M n:=((hIpU ip hip).mp hib).trans ((hIpU (sc M n) (le_refl A C _)).mp hIn).symm
  subst ip
  obtain ⟨old,hold,hOld,hVal⟩:=hread.2.2.2.2
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2 J (lt_le A _ _ (tapeLt3370 A P 4 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 4 (by decide)))).1
  have he:old=h:=((hp old hold).mp hOld).trans ((hp h ho).mp hHead).symm
  subst old
  have he:w4=num M tr:=pairUnique3229 A P W _ _ _ hVal hRead
  subst w4
  obtain ⟨aa,haa,ea⟩:=finiteIndex2973 A P a 3 ha
  obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 hw0
  obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
  obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 hw2
  obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 hw3
  subst a;subst w0;subst w1;subst w2;subst w3
  let r:=stdScan3362 s aa v0 v1 v2 v3 tr
  have hScan:scanRowI M S (num M aa) (num M v0) (num M v1) (num M v2) (num M v3) (num M tr)=num M r:=scanNum3362 A P s aa v0 v1 v2 v3 tr
  have hrBound:=scanBound3237 A P S q' (num M aa) (num M v0) (num M v1) (num M v2) (num M v3) (num M tr) hSL ha hw0 hw1 hw2 hw3 hw4
  rw [hScan] at hwork hnext hni hrBound
  obtain ⟨hD,hW,hM,hI⟩:=hTable aa v0 v1 v2 v3 haa hv0 hv1 hv2 hv3
  have hwr:pairAtI M e (actionAtI M q' b' (num M r) J) (num M wr):=by
    rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hW
  have hmv:pairAtI M e (actionAtI M q' b' (num M r) ((M).add (sc M (num M 5)) J)) (num M mv):=by
    rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hM
  have hia:pairAtI M e (actionAtI M q' b' (num M r) (num M 5)) (M).one:=by
    rw [actionNum3362 A P,oneNum3370 A P];exact embeddedPair3362 A P raw _ _ hI
  obtain ⟨ia,_,hIa,p,_,hp,hm⟩:=hni
  have he:ia=(M).one:=pairUnique3229 A P e _ _ _ hIa hia
  subst ia
  have hpEq:p=sc M n:=inputMoveUnique3269 A P (sc M n) p (sc M n) (M).one (sc M n) hm (Or.inr (Or.inl ⟨rfl,rfl⟩))
  subst p
  have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
    have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
  have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
  obtain ⟨st,hst,hstBit,hBits⟩:=hnext
  have hActual:destRel3229 A P q' b' e W (num M r) st:=⟨by rw [←scEq3005 A P];exact hst,
    fun j hj=>hBits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have hEq:=codeDestCopies3237 A P q' b' e W W (num M r) st (num M dst) hTrace.static hTrace.static hrBound hActual
    (embeddedDest3362 A P raw W q b r dst hd hRank hD)
  exact ⟨num M r,hwork,hwr,hmv,hEq ▸ hstBit,hp⟩

-- Execute the selected physical row, derive exact workhead, changed
-- trit and all untouched physical cell bits.
include P in
theorem capStep3402(raw:List Bool)(q b s tr dst wr mv:Nat)(hs:s<q)(hd:dst≤q+1)
    (n T i h h' W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
    (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i (sc M n)) W)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J h) W)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) (num M tr))
    (hTable:StdCapRow3402 raw q b s tr dst wr mv)
    (hMove:moveI M h h' (num M mv)):
    let q':=num M q
    let b':=num M b
    (M).bit (stateAtI M q' b' n T (sc M i) (num M dst)) W∧
    (M).bit (inputAtI M q' b' n T (sc M i) (sc M n)) W∧
    (M).bit (headAtI M q' b' n T (sc M i) J h') W∧
    leP A h' T∧
    pairAtI M W (cellAtI M q' b' n T (sc M i) J h) (num M wr)∧
    ∀p,leP A p T→p≠h→
       ((M).bit (cellAtI M q' b' n T i J p) W↔(M).bit (cellAtI M q' b' n T (sc M i) J p) W)∧
       ((M).bit (sc M (cellAtI M q' b' n T i J p)) W↔(M).bit (sc M (cellAtI M q' b' n T (sc M i) J p)) W):=by
  obtain ⟨r,hWork,hWr,hMv,hState,hInput⟩:=capLive3402 A P raw q b s tr dst wr mv hs hd n T i h W F hTrace hi ho hSt hIn hHead hRead hTable
  obtain ⟨new,hn,hNew,hm,hCells⟩:=chosenWork3330 A P (num M q) (num M b) n T i r (embedWord2973 A raw) W
    J h (num M wr) (num M mv) (tapeLt3370 A P 4 (by decide)) (hTrace.shape i (lt_le A _ _ hi)) hWork ho hHead hWr hMv
  have he:new=h':=moveUnique3269 A P _ _ _ _ hm hMove
  subst new
  exact ⟨hState,hInput,hNew,hn,(hCells h ho).1 rfl,fun p hp he=>(hCells p hp).2 he⟩
#print axioms capLive3402
#print axioms capStep3402
end ATG.PAResearch.L3402
