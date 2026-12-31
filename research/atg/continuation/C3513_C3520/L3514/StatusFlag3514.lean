import Exhaust3506
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.PAResearch.L3426 ATG.PAResearch.L3506 ATG.PAResearch.L3434
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2
local notation "K" => num M 3

-- Exact actual tape0 status flag written while width sentinel is read.
def StdFlagRow3514(raw:List Bool)(q b s a tr wd dst:Nat):Prop:=
 ∀w0 w1 w4:Nat,w0≤2→w1≤2→w4≤2→
 let r:=stdScan3362 s a w0 w1 tr wd w4
 beValue (stdDest3362 raw q b r)=dst∧
 StdPair3362 raw (stdAction3362 q b r 0) 1∧
 StdPair3362 raw (stdAction3362 q b r 6) 1

include P in
theorem statusLive3514(raw:List Bool)(q b s a0 tr wd dst:Nat)(hs:s<q)(hd:dst≤q+1)
    (n T i ip h wh W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)(hip0:leP A ip (sc M n))
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
    (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i ip) W)
    (hSym:inputSymbolI M n ip (num M a0) F)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J h) W)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) (num M tr))
    (hWH:leP A wh T)
    (hWHead:(M).bit (headAtI M (num M q) (num M b) n T i K wh) W)
    (hWRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i K wh) (num M wd))
    (hTable:StdFlagRow3514 raw q b s a0 tr wd dst):
    let q':=num M q
    let b':=num M b
    let e:=embedWord2973 A raw
    ∃r,workI M q' b' n T i r e W∧
      pairAtI M e (actionAtI M q' b' r (num M 0)) (num M 1)∧
      pairAtI M e (actionAtI M q' b' r (num M 6)) (num M 1)∧
      (M).bit (stateAtI M q' b' n T (sc M i) (num M dst)) W:=by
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
  obtain ⟨ip0,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hSL)
  obtain ⟨p,_,hIpU⟩:=hShape.2.1
  have hipEq:ip0=ip:=((hIpU ip0 hip).mp hib).trans ((hIpU ip hip0).mp hIn).symm
  subst ip0
  have hAE:a=num M a0:=inputSymbolUnique3269 A P n ip a (num M a0) F ha' hSym
  subst a
  obtain ⟨old,hold,hOld,hVal⟩:=hread.2.2.1
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2 J (lt_le A _ _ (tapeLt3370 A P 2 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 2 (by decide)))).1
  have he:old=h:=((hp old hold).mp hOld).trans ((hp h ho).mp hHead).symm
  subst old
  have he:w2=num M tr:=pairUnique3229 A P W _ _ _ hVal hRead
  subst w2
  obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 hw0
  obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
  obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 hw4
  obtain ⟨old3,hold3,hOld3,hVal3⟩:=hread.2.2.2.1
  obtain ⟨p,_,_,hp3⟩:=(hShape.2.2 K (lt_le A _ _ (tapeLt3370 A P 3 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 3 (by decide)))).1
  have he3:old3=wh:=((hp3 old3 hold3).mp hOld3).trans ((hp3 wh hWH).mp hWHead).symm
  subst old3
  have he3:w3=num M wd:=pairUnique3229 A P W _ _ _ hVal3 hWRead
  subst w3
  subst w0;subst w1;subst w4
  let r:=stdScan3362 s a0 v0 v1 tr wd v4
  have hScan:scanRowI M S (num M a0) (num M v0) (num M v1) (num M tr) (num M wd) (num M v4)=num M r:=scanNum3362 A P s a0 v0 v1 tr wd v4
  have hrBound:=scanBound3237 A P S q' (num M a0) (num M v0) (num M v1) (num M tr) (num M wd) (num M v4) hSL ha hw0 hw1 hw2 hw3 hw4
  rw [hScan] at hwork hnext hni hrBound
  obtain ⟨hD,hW,hM⟩:=hTable v0 v1 v4 hv0 hv1 hv4
  have hwr:pairAtI M e (actionAtI M q' b' (num M r) (num M 0)) (num M 1):=by
    rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hW
  have hmv:pairAtI M e (actionAtI M q' b' (num M r) (num M 6)) (num M 1):=by
    rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hM
  have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
    have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
  have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
  obtain ⟨st,hst,hstBit,hBits⟩:=hnext
  have hActual:destRel3229 A P q' b' e W (num M r) st:=⟨by rw [←scEq3005 A P];exact hst,
    fun j hj=>hBits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have hEq:=codeDestCopies3237 A P q' b' e W W (num M r) st (num M dst) hTrace.static hTrace.static hrBound hActual
    (embeddedDest3362 A P raw W q b r dst hd hRank hD)
  exact ⟨num M r,hwork,hwr,hmv,hEq ▸ hstBit⟩


include P in
theorem statusWrite3514(raw:List Bool)(q b:Nat)(hq:28<q)
 (n T i ip W F fh:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hip:leP A ip (sc M n))(hWidth:leP A (sc M n) T)(hFH:leP A fh T)
 (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M 28)) W)
 (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i ip) W)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J (sc M n)) W)
 (hWidthHead:(M).bit (headAtI M (num M q) (num M b) n T i K (sc M n)) W)
 (hFlagHead:(M).bit (headAtI M (num M q) (num M b) n T i (num M 0) fh) W)
 (hMeasure:Measured3394 A P (num M q) (num M b) n T i n W)
 (hRight:pairAtI M W (cellAtI M (num M q) (num M b) n T i J (sc M n)) (num M 2))
 (hTable:∀a:Nat,a≤3→StdFlagRow3514 raw q b 28 a 2 2 5):
 (M).bit (stateAtI M (num M q) (num M b) n T (sc M i) (num M 5)) W∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M i) (num M 0) fh) W∧
 pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M i) (num M 0) fh) (num M 1):=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hWR:pairAtI M W (cellAtI M (num M q) (num M b) n T i K (sc M n)) (num M 2):=by
  rw [scEq3005 A P]
  exact Or.inr (Or.inr ⟨rfl,hMeasure.2.2.1,hMeasure.2.2.2⟩)
 obtain ⟨r,hWork,hWr,hMv,hState⟩:=statusLive3514 A P raw q b 28 a 2 2 5 (by omega) (by omega)
  n T i ip (sc M n) (sc M n) W F hTrace hi hWidth hip hSt hIn hSym hHead hRight hWidth hWidthHead hWR (hTable a ha)
 have hMv':pairAtI M (embedWord2973 A raw) (actionAtI M (num M q) (num M b) r ((M).add (sc M (num M 5)) (num M 0))) (num M 1):=by
  rw [moveField3370 A P];exact hMv
 obtain ⟨new,hn,hNew,hm,hCells⟩:=chosenWork3330 A P (num M q) (num M b) n T i r (embedWord2973 A raw) W
  (num M 0) fh (num M 1) (num M 1) (tapeLt3370 A P 0 (by decide)) (hTrace.shape i (lt_le A _ _ hi)) hWork hFH hFlagHead hWr hMv'
 have he:new=fh:=moveUnique3269 A P _ _ _ _ hm (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
 subst new
 exact ⟨hState,hNew,(hCells fh hFH).1 rfl⟩

#print axioms statusLive3514
#print axioms statusWrite3514
end ATG.PAResearch.L3514
