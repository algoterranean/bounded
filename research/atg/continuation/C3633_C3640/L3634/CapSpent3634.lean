import ReentryFull3610
namespace ATG.PAResearch.L3634
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 4
local notation "K" => num M 0

-- Literal old verifier row: selected input symbol and candidate trit,
-- all other work scans unrestricted. Actual old input/work moves.
def StdFlagCapRow3634(raw:List Bool)(q b s a tr wd dst wr mv im:Nat):Prop:=
  ∀w1 w2 w3:Nat,w1≤2→w2≤2→w3≤2→
    let r:=stdScan3362 s a wd w1 w2 w3 tr
    beValue (stdDest3362 raw q b r)=dst∧
    StdPair3362 raw (stdAction3362 q b r 4) wr∧
    StdPair3362 raw (stdAction3362 q b r 10) mv∧
    StdPair3362 raw (stdAction3362 q b r 5) im

include P in
theorem flagCapLive3634(raw:List Bool)(q b s a0 tr wd dst wr mv im:Nat)(hs:s<q)(hd:dst≤q+1)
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
    (hTable:StdFlagCapRow3634 raw q b s a0 tr wd dst wr mv im):
    let q':=num M q
    let b':=num M b
    let e:=embedWord2973 A raw
    ∃r,workI M q' b' n T i r e W∧
      pairAtI M e (actionAtI M q' b' r J) (num M wr)∧
      pairAtI M e (actionAtI M q' b' r ((M).add (sc M (num M 5)) J)) (num M mv)∧
      (M).bit (stateAtI M q' b' n T (sc M i) (num M dst)) W∧
      nextInputI M q' b' n T i r ip e W∧
      pairAtI M e (actionAtI M q' b' r (num M 5)) (num M im):=by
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
  obtain ⟨old,hold,hOld,hVal⟩:=hread.2.2.2.2
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2 J (lt_le A _ _ (tapeLt3370 A P 4 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 4 (by decide)))).1
  have he:old=h:=((hp old hold).mp hOld).trans ((hp h ho).mp hHead).symm
  subst old
  have he:w4=num M tr:=pairUnique3229 A P W _ _ _ hVal hRead
  subst w4
  obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 hw3
  obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
  obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 hw2
  obtain ⟨old3,hold3,hOld3,hVal3⟩:=hread.1
  obtain ⟨p,_,_,hp3⟩:=(hShape.2.2 K (lt_le A _ _ (tapeLt3370 A P 0 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 0 (by decide)))).1
  have he3:old3=wh:=((hp3 old3 hold3).mp hOld3).trans ((hp3 wh hWH).mp hWHead).symm
  subst old3
  have he3:w0=num M wd:=pairUnique3229 A P W _ _ _ hVal3 hWRead
  subst w0
  subst w3;subst w1;subst w2
  let r:=stdScan3362 s a0 wd v1 v2 v3 tr
  have hScan:scanRowI M S (num M a0) (num M wd) (num M v1) (num M v2) (num M v3) (num M tr)=num M r:=scanNum3362 A P s a0 wd v1 v2 v3 tr
  have hrBound:=scanBound3237 A P S q' (num M a0) (num M wd) (num M v1) (num M v2) (num M v3) (num M tr) hSL ha hw0 hw1 hw2 hw3 hw4
  rw [hScan] at hwork hnext hni hrBound
  obtain ⟨hD,hW,hM,hI⟩:=hTable v1 v2 v3 hv1 hv2 hv3
  have hwr:pairAtI M e (actionAtI M q' b' (num M r) J) (num M wr):=by
    rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hW
  have hmv:pairAtI M e (actionAtI M q' b' (num M r) ((M).add (sc M (num M 5)) J)) (num M mv):=by
    rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hM
  have hia:pairAtI M e (actionAtI M q' b' (num M r) (num M 5)) (num M im):=by
    rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hI
  have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
    have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
  have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
  obtain ⟨st,hst,hstBit,hBits⟩:=hnext
  have hActual:destRel3229 A P q' b' e W (num M r) st:=⟨by rw [←scEq3005 A P];exact hst,
    fun j hj=>hBits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have hEq:=codeDestCopies3237 A P q' b' e W W (num M r) st (num M dst) hTrace.static hTrace.static hrBound hActual
    (embeddedDest3362 A P raw W q b r dst hd hRank hD)
  exact ⟨num M r,hwork,hwr,hmv,hEq ▸ hstBit,hni,hia⟩

include P in
theorem flagCapStep3634(raw:List Bool)(q b s a0 tr wd dst wr mv im:Nat)(hs:s<q)(hd:dst≤q+1)
    (n T i ip ip' h h' wh W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)(hip:leP A ip (sc M n))
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
    (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i ip) W)
    (hSym:inputSymbolI M n ip (num M a0) F)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J h) W)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) (num M tr))
    (hWH:leP A wh T)
    (hWHead:(M).bit (headAtI M (num M q) (num M b) n T i K wh) W)
    (hWRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i K wh) (num M wd))
    (hTable:StdFlagCapRow3634 raw q b s a0 tr wd dst wr mv im)
    (hMove:moveI M h h' (num M mv))
    (hIMove:inputMoveI M ip ip' (num M im) (sc M n)):
    let q':=num M q
    let b':=num M b
    (M).bit (stateAtI M q' b' n T (sc M i) (num M dst)) W∧
    (M).bit (inputAtI M q' b' n T (sc M i) ip') W∧
    (M).bit (headAtI M q' b' n T (sc M i) J h') W∧
    leP A h' T∧
    pairAtI M W (cellAtI M q' b' n T (sc M i) J h) (num M wr)∧
    ∀p,leP A p T→p≠h→
       ((M).bit (cellAtI M q' b' n T i J p) W↔(M).bit (cellAtI M q' b' n T (sc M i) J p) W)∧
       ((M).bit (sc M (cellAtI M q' b' n T i J p)) W↔(M).bit (sc M (cellAtI M q' b' n T (sc M i) J p)) W):=by
  obtain ⟨r,hWork,hWr,hMv,hState,hNext,hIA⟩:=flagCapLive3634 A P raw q b s a0 tr wd dst wr mv im hs hd n T i ip h wh W F hTrace hi ho hip hSt hIn hSym hHead hRead hWH hWHead hWRead hTable
  obtain ⟨ia,_,hIa,p,_,hInput,hmI⟩:=hNext
  have he:ia=num M im:=pairUnique3229 A P (embedWord2973 A raw) _ _ _ hIa hIA
  subst ia
  have he:p=ip':=inputMoveUnique3269 A P _ _ _ _ _ hmI hIMove
  subst p
  obtain ⟨new,hn,hNew,hm,hCells⟩:=chosenWork3330 A P (num M q) (num M b) n T i r (embedWord2973 A raw) W
    J h (num M wr) (num M mv) (tapeLt3370 A P 4 (by decide)) (hTrace.shape i (lt_le A _ _ hi)) hWork ho hHead hWr hMv
  have he:new=h':=moveUnique3269 A P _ _ _ _ hm hMove
  subst new
  exact ⟨hState,hInput,hNew,hn,(hCells h ho).1 rfl,fun p hp he=>(hCells p hp).2 he⟩
#print axioms flagCapLive3634
#print axioms flagCapStep3634

open ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3434
include P in
theorem capFromSpent3634(raw:List Bool)(q b:Nat)(hq:7<q)
 (n T row W F ip fh total:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A row T)(hip:leP A ip (sc M n))(hf:leP A fh T)
 (hSize:leP A (sc M total) T)
 (hSt:(M).bit (stateAtI M (num M q) (num M b) n T row (num M 5)) W)
 (hInput:(M).bit (inputAtI M (num M q) (num M b) n T row ip) W)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T row J A.zero) W)
 (hFlag:FlagZero3530 A P (num M q) (num M b) n T row W fh)
 (hCap:CapTape3522 A P (num M q) (num M b) n T row W total A.zero)
 (hTable:∀a:Nat,a≤3→StdFlagCapRow3634 raw q b 5 a 2 0 7 2 2 1):
 (M).bit (stateAtI M (num M q) (num M b) n T (sc M row) (num M 7)) W∧
 (M).bit (inputAtI M (num M q) (num M b) n T (sc M row) ip) W∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M row) J (sc M A.zero)) W∧
 CapTape3522 A P (num M q) (num M b) n T (sc M row) W total A.zero:=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hMove:moveI M A.zero (sc M A.zero) (num M 2):=Or.inr (Or.inr ⟨rfl,rfl⟩)
 have hIM:inputMoveI M ip ip (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 obtain ⟨hs,hIn,hh,_,hWrite,hKeep⟩:=flagCapStep3634 A P raw q b 5 a 2 0 7 2 2 1 (by omega) (by omega)
   n T row ip ip A.zero (sc M A.zero) fh W F hTrace hi (zero_le A C _) hip hSt hInput hSym hHead hCap.1 hf hFlag.1 hFlag.2 (hTable a ha) hMove hIM
 refine ⟨hs,hIn,hh,quietCap3538 A P _ _ _ _ _ _ _ _ _ ?_ hSize hCap⟩
 intro p hp
 by_cases he:p=A.zero
 · subst p;exact pairBits3269 A P W W _ _ (num M 2) hCap.1 hWrite
 · exact hKeep p hp he
#print axioms capFromSpent3634
end ATG.PAResearch.L3634

