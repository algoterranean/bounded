import MeasureFind3618
namespace ATG.PAResearch.L3626
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.PAResearch.L3346 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
open Arithmetic (feval teval)

open ATG.PAResearch.L3618 ATG.PAResearch.L3554

-- k already erased interior cells of the measured unary tape.
def WipeMeasure3626(q b n T row W k ip:A.α):Prop:=
 (M).bit (stateAtI M q b n T row (N 11)) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row (N 3) (sc M k)) W∧
 pairAtI M W (cellAtI M q b n T row (N 3) A.zero) (N 2)∧
 pairAtI M W (cellAtI M q b n T row (N 3) (sc M n)) (N 2)∧
 (∀p,ltP A p k→pairAtI M W (cellAtI M q b n T row (N 3) (sc M p)) (N 0))∧
 (∀p,leP A k p→ltP A p n→pairAtI M W (cellAtI M q b n T row (N 3) (sc M p)) (N 1))

def BackWiped3626(q b n T row W k ip:A.α):Prop:=
 (M).bit (stateAtI M q b n T row (N 13)) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row (N 3) k) W∧
 pairAtI M W (cellAtI M q b n T row (N 3) A.zero) (N 2)∧
 (∀p,ltP A p (sc M n)→pairAtI M W (cellAtI M q b n T row (N 3) (sc M p)) (N 0))

include P in
theorem wipeMeasureEntry3626(q b n T row W ip:A.α)
 (hs:(M).bit (stateAtI M q b n T row (N 11)) W)
 (hi:(M).bit (inputAtI M q b n T row ip) W)
 (hh:(M).bit (headAtI M q b n T row (N 3) (sc M A.zero)) W)
 (hm:Measured3394 A P q b n T row n W):
 WipeMeasure3626 A P q b n T row W A.zero ip:=by
 refine ⟨hs,hi,hh,Or.inr (Or.inr ⟨rfl,hm.2.1.1,hm.2.1.2⟩),?_,?_,?_⟩
 · rw [scEq3005 A P];exact Or.inr (Or.inr ⟨rfl,hm.2.2.1,hm.2.2.2⟩)
 · intro p hp;exact False.elim (lt_not_le A C _ _ hp (zero_le A C _))
 · intro p _ hp
   rw [scEq3005 A P]
   exact Or.inr (Or.inl ⟨(oneNum3370 A P).symm,(hm.1 p hp).1,(hm.1 p hp).2⟩)

include P in
theorem wipeMeasureStep3626(raw:List Bool)(q b:Nat)(hq:13<q)
 (n T row W F k ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A row T)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)(hk:ltP A k n)
 (hB:WipeMeasure3626 A P (N q) (N b) n T row W k ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 1 11 0 2 1):
 WipeMeasure3626 A P (N q) (N b) n T (sc M row) W (sc M k) ip:=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hK:leP A (sc M k) T:=by
   rw [scEq3005 A P]
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) (le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hn)
 have hRead:=hB.2.2.2.2.2.2 k (le_refl A C _) hk
 have hMove:moveI M (sc M k) (sc M (sc M k)) (N 2):=Or.inr (Or.inr ⟨rfl,rfl⟩)
 have hIM:inputMoveI M ip ip (N 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 obtain ⟨hs,hIn,hh,_,hWrite,hKeep⟩:=measureStep3618 A P raw q b 11 a 1 11 0 2 1 (by omega) (by omega)
   n T row ip ip (sc M k) (sc M (sc M k)) W F hTrace hi hK hip hB.1 hB.2.1 hSym hB.2.2.1 hRead (hTable a ha) hMove hIM
 have hN:sc M n≠sc M k:=by
   rw [scEq3005 A P,scEq3005 A P]
   intro he
   exact ((strictPA3085 A P _ _).mpr hk).2 ((C).inj _ _ he).symm
 have hZ:A.zero≠sc M k:=by rw [scEq3005 A P];exact Ne.symm ((C).noZero _)
 have hTransport(p tr:A.α)(hp:leP A p T)(hne:p≠sc M k):
   pairAtI M W (cellAtI M (N q) (N b) n T row (N 3) p) tr→
   pairAtI M W (cellAtI M (N q) (N b) n T (sc M row) (N 3) p) tr:=by
   exact (pairTransport3245 A P W W _ _ _ (hKeep p hp hne).1 (hKeep p hp hne).2).mp
 refine ⟨hs,hIn,hh,hTransport _ _ (zero_le A C _) hZ hB.2.2.2.1,
   hTransport _ _ hn hN hB.2.2.2.2.1,?_,?_⟩
 · intro p hp
   rw [scEq3005 A P] at hp
   rcases (le_lt_or_eq A C _ _).mp ((lt_succ_le A C _ _).mp hp) with hlt|he
   · have hP:leP A (sc M p) T:=by
       rw [scEq3005 A P];exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hlt) (le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hK)
     have hNe:sc M p≠sc M k:=by
       rw [scEq3005 A P,scEq3005 A P]
       exact fun e=>((strictPA3085 A P _ _).mpr hlt).2 ((C).inj _ _ e)
     exact hTransport _ _ hP hNe (hB.2.2.2.2.2.1 p hlt)
   · subst p;exact hWrite
 · intro p hp hpN
   have hlt:ltP A k p:=by rw [scEq3005 A P] at hp;exact (succ_le_lt A C _ _).mp hp
   have hP:leP A (sc M p) T:=by
     rw [scEq3005 A P];exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hpN) (le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hn)
   have hNe:sc M p≠sc M k:=by
     rw [scEq3005 A P,scEq3005 A P]
     exact fun e=>((strictPA3085 A P _ _).mpr hlt).2 ((C).inj _ _ e).symm
   exact hTransport _ _ hP hNe (hB.2.2.2.2.2.2 p (lt_le A _ _ hlt) hpN)

include P in
theorem wipeMeasureExit3626(raw:List Bool)(q b:Nat)(hq:13<q)
 (n T row W F ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A row T)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)
 (hB:WipeMeasure3626 A P (N q) (N b) n T row W n ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 2 13 0 0 1):
 BackWiped3626 A P (N q) (N b) n T (sc M row) W n ip:=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hMove:moveI M (sc M n) n (N 0):=Or.inl ⟨rfl,Or.inr rfl⟩
 have hIM:inputMoveI M ip ip (N 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 obtain ⟨hs,hIn,hh,_,hWrite,hKeep⟩:=measureStep3618 A P raw q b 11 a 2 13 0 0 1 (by omega) (by omega)
   n T row ip ip (sc M n) n W F hTrace hi hn hip hB.1 hB.2.1 hSym hB.2.2.1 hB.2.2.2.2.1 (hTable a ha) hMove hIM
 have hNe:A.zero≠sc M n:=by rw [scEq3005 A P];exact Ne.symm ((C).noZero _)
 have hZ:=hKeep A.zero (zero_le A C _) hNe
 refine ⟨hs,hIn,hh,(pairTransport3245 A P W W _ _ _ hZ.1 hZ.2).mp hB.2.2.2.1,?_⟩
 intro p hp
 rw [scEq3005 A P] at hp
 rcases (le_lt_or_eq A C _ _).mp ((lt_succ_le A C _ _).mp hp) with hlt|he
 · have hP:leP A (sc M p) T:=by
     rw [scEq3005 A P];exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hlt) (le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hn)
   have hNe':sc M p≠sc M n:=by
     rw [scEq3005 A P,scEq3005 A P]
     exact fun e=>((strictPA3085 A P _ _).mpr hlt).2 ((C).inj _ _ e)
   have hK:=hKeep _ hP hNe'
   exact (pairTransport3245 A P W W _ _ _ hK.1 hK.2).mp (hB.2.2.2.2.2.1 p hlt)
 · subst p;exact hWrite

#print axioms wipeMeasureEntry3626
#print axioms wipeMeasureStep3626
#print axioms wipeMeasureExit3626

def wipeMeasureD3626:DFormula:=dand
 (bitD (.var 5) (stateT3346 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (nTerm3101 11)))
 (dand (bitD (.var 5) (inputT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 9)))
  (dand (bitD (.var 5) (headT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ (.var 8))))
   (dand (twoBitsD3346 (.var 5) (cellT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero))
    (dand (twoBitsD3346 (.var 5) (cellT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.succ (.var 2))))
     (dand (.all (.imp (dlt (.var 0) (.var 9))
        (zeroBitsD3586 (.var 6) (cellT3386 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.succ (.var 0))))))
       (.all (.imp (dle (.var 9) (.var 0)) (.imp (dlt (.var 0) (.var 3))
        (oneBitsD3346 (.var 6) (cellT3386 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.succ (.var 0))))))))))))

theorem wipeMeasureExact3626(q b n T row W x width k ip:A.α):
 feval E (clearPrefixEnv3610 A q b n T row W x width k ip) wipeMeasureD3626↔
 WipeMeasure3626 A P q b n T row W k ip:=by
 unfold wipeMeasureD3626 WipeMeasure3626
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,stateTExact3346 A P,bitD_internal E H Q,inputTExact3386 A P,
   bitD_internal E H Q,headTExact3386 A P,twoPairExact3586 A P,cellTExact3386 A P,
   twoPairExact3586 A P,cellTExact3386 A P]
 simp only [Arithmetic.teval,clearPrefixEnv3610,nTermEval3101 A P]
 rw [scEq3005 A P k,scEq3005 A P n]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr
 · apply forall_congr';intro p
   change (feval E _ (dlt _ _)→feval E _ (zeroBitsD3586 _ _))↔_
   rw [Arithmetic.dlt_eval E H,zeroBitsExact3586 A P,cellTExact3386 A P,scEq3005 A P];rfl
 · apply forall_congr';intro p
   change (feval E _ (dle _ _)→feval E _ (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
   rw [Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H,onePairExact3586 A P,cellTExact3386 A P,scEq3005 A P];rfl

-- [k,n,q,b,n,T,start,W,x,ip] via earlier clearScanEnv.
def wipeMap3626:TS:=fun j=>
 if j=0 then .var 2 else if j=1 then .var 3 else if j=2 then .var 4 else if j=3 then .var 5 else
 if j=4 then .add (.var 6) (.var 0) else if j=5 then .var 7 else if j=6 then .var 8 else if j=7 then .var 1 else if j=8 then .var 0 else .var 9

def wipeScanD3626:DFormula:=.imp (dle (.var 0) (.var 1)) (substF wipeMap3626 wipeMeasureD3626)

theorem wipeScanExact3626(k n q b T start W x ip:A.α):
 feval E (Arithmetic.push k (clearScanEnv3610 A n q b n T start W x ip)) wipeScanD3626↔
 (leP A k n→WipeMeasure3626 A P q b n T (A.add start k) W k ip):=by
 unfold wipeScanD3626
 change (feval E _ (dle _ _)→feval E _ (substF _ _))↔_
 rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval]
 have he:Arithmetic.envT E (Arithmetic.push k (clearScanEnv3610 A n q b n T start W x ip)) wipeMap3626=
   clearPrefixEnv3610 A q b n T (A.add start k) W x n k ip:=by
   funext j
   unfold Arithmetic.envT wipeMap3626
   by_cases hj:j<9
   · have hJ:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8:=by omega
     rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
   · have h0:j≠0:=by omega
     have h1:j≠1:=by omega
     have h2:j≠2:=by omega
     have h3:j≠3:=by omega
     have h4:j≠4:=by omega
     have h5:j≠5:=by omega
     have h6:j≠6:=by omega
     have h7:j≠7:=by omega
     have h8:j≠8:=by omega
     simp only [clearPrefixEnv3610,h0,h1,h2,h3,h4,h5,h6,h7,h8,if_false]
     rfl
 rw [he,wipeMeasureExact3626 A P]
 rfl

include P in
theorem wipeMeasureAt3626(raw:List Bool)(q b:Nat)(hq:13<q)
 (n T start W F x ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start n) T)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)
 (hBase:WipeMeasure3626 A P (N q) (N b) n T start W A.zero ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 1 11 0 2 1)
 (k:A.α)(hk:leP A k n):
 WipeMeasure3626 A P (N q) (N b) n T (A.add start k) W k ip:=by
 let ρ:=clearScanEnv3610 A n (N q) (N b) n T start W x ip
 have hb:feval E (Arithmetic.push A.zero ρ) wipeScanD3626:=(wipeScanExact3626 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>by rwa [(C).add0])
 have hs:∀k,feval E (Arithmetic.push k ρ) wipeScanD3626→feval E (Arithmetic.push (A.succ k) ρ) wipeScanD3626:=by
   intro k hk
   apply (wipeScanExact3626 A P _ _ _ _ _ _ _ _ _).mpr
   intro hK
   have hlt:ltP A k n:=(succ_le_lt A C _ _).mp hK
   have hF:=(wipeScanExact3626 A P _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt)
   have hi:ltP A (A.add start k) T:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hNext:=wipeMeasureStep3626 A P raw q b hq n T (A.add start k) W F k ip hTrace hi hip hn hlt hF hTable
   rw [(C).addS,←scEq3005 A P,←scEq3005 A P]
   exact hNext
 exact (wipeScanExact3626 A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C wipeScanD3626 ρ hb hs k) hk

include P in
theorem wipeMeasureAll3626(raw:List Bool)(q b:Nat)(hq:13<q)
 (n T start W F x ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start n) T)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)
 (hBase:WipeMeasure3626 A P (N q) (N b) n T start W A.zero ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 1 11 0 2 1)
 (hExit:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 2 13 0 0 1):
 BackWiped3626 A P (N q) (N b) n T (sc M (A.add start n)) W n ip:=by
 exact wipeMeasureExit3626 A P raw q b hq n T (A.add start n) W F ip hTrace hEnd hip hn
   (wipeMeasureAt3626 A P raw q b hq n T start W F x ip hTrace hEnd hip hn hBase hTable n (le_refl A C _)) hExit
#print axioms wipeMeasureExact3626
#print axioms wipeScanExact3626
#print axioms wipeMeasureAt3626
#print axioms wipeMeasureAll3626
end ATG.PAResearch.L3626
