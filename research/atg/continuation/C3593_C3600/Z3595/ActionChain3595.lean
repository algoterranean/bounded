import ActionToken3595
namespace ATG.PAResearch.Z3595
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
noncomputable def actVAt3595(H:Nat→A.α→A.α)(V:A.α→A.α→A.α)(val:Nat→Nat):Nat→A.α→A.α→A.α
 | Nat.zero => V
 | Nat.succ k => actV3595 A P (H k) (actVAt3595 H V val k) k (val k)
include P in
theorem actStreamCode3595(H:Nat→A.α→A.α)(V:A.α→A.α→A.α)(val:Nat→Nat)(j:Nat)(p:A.α):
 actVAt3595 A P H V val j (num M 3) p=V (num M 3) p:=by
 induction j with
 |zero=>rfl
 |succ j ih=>
   change actV3595 A P (H j) (actVAt3595 A P H V val j) j (val j) (num M 3) p=_
   rw [actCodePreserved3595 A P,ih]
def actStreamState3595(t j:Nat):Nat:=if j<6 then actRead3595 t j else actFinal3595 t
theorem actStreamNext3595(t j:Nat)(hj:j<6):
 actNext3595 t j=actStreamState3595 t (j+1):=by
 unfold actNext3595 actStreamState3595
 by_cases h:j<5 <;> by_cases h':j+1<6 <;> simp [h,h'] <;> omega

-- Actual six decoded source commands on the same W.  The only
-- externally finite induction is on the six original action tokens.
-- The caller provides actual source input symbols/motion and work-head
-- motion enumerated by these action tokens; no future physical frame.
include P in
theorem actualSixActions3595(raw:List Bool)(tag:Nat)(aa uu vv:Nat→Nat)
 (n T start W F base:A.α)(ip:Nat→A.α)(H:Nat→A.α→A.α)(V:A.α→A.α→A.α)
 (ht:tag≤2)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M (actRead3595 tag 0)) (ip 0) W (H 0) V)
 (hEnd:leP A (pairPos3587 A start (num M 6)) T)
 (hCodeHead:∀j,j≤6→H j (num M 3)=pairPos3587 A base (num M j))
 (hCode:∀j,j<6→uu j<2∧vv j<2∧2*uu j+vv j≤2∧
   V (num M 3) (pairPos3587 A base (num M j))=num M (uu j)∧
   V (num M 3) (A.succ (pairPos3587 A base (num M j)))=num M (vv j))
 (hInputs:∀j,j<6→aa j≤3∧inputSymbolI M n (ip j) (num M (aa j)) F∧leP A (ip j) (sc M n))
 (hIM:∀j,j<6→inputMoveI M (ip j) (ip (j+1)) (num M (actIM3595 j (2*uu j+vv j))) (sc M n))
 (hMoves:∀j,j<6→∀k,k<5→moveI M
   (atHead3555 A P (H j) 3 (A.succ (pairPos3587 A base (num M j))) (num M k))
   (H (j+1) (num M k)) (num M (actMv3595 j (2*uu j+vv j) k)))
 (hRows:OActionRows3595 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (pairPos3587 A start (num M 6))
  (num M (actFinal3595 tag)) (ip 6) W (H 6) (actVAt3595 A P H V (fun j=>2*uu j+vv j) 6):=by
 let val:=fun j=>2*uu j+vv j
 have all:∀j:Nat,j≤6→Frame3378 A P (num M 2202) (num M 12) n T
   (pairPos3587 A start (num M j)) (num M (actStreamState3595 tag j)) (ip j) W (H j) (actVAt3595 A P H V val j):=by
   intro j;induction j with
   |zero=>
     intro hj
     change Frame3378 A P (num M 2202) (num M 12) n T (pairPos3587 A start A.zero)
       (num M (actStreamState3595 tag 0)) (ip 0) W (H 0) V
     rw [pairPosZero3587 A P];exact hBase
   |succ j ih=>
     intro hj
     have hj':j<6:=by omega
     have hPay:leP A (A.succ (A.succ (pairPos3587 A start (num M j)))) T:=by
       rw [←pairPosNumSucc3587 A P]
       apply le_trans A C _ _ _ _ hEnd
       apply pairPosLe3587 A P
       rcases Nat.lt_or_eq_of_le hj with he|he
       · exact lt_le A _ _ (numLt3362 A P (j+1) 6 he)
       · rw [he];exact le_refl A C _
     have hf:=ih (by omega)
     have hst:actStreamState3595 tag j=actRead3595 tag j:=by simp [actStreamState3595,hj']
     rw [hst] at hf
     obtain ⟨hu,hv,hval,huBit,hvBit⟩:=hCode j hj'
     obtain ⟨ha,hIn,hIp⟩:=hInputs j hj'
     have huBit':actVAt3595 A P H V val j (num M 3) (pairPos3587 A base (num M j))=num M (uu j):=by
       rw [actStreamCode3595 A P];exact huBit
     have hvBit':actVAt3595 A P H V val j (num M 3) (A.succ (pairPos3587 A base (num M j)))=num M (vv j):=by
       rw [actStreamCode3595 A P];exact hvBit
     have hf':=actualActionToken3595 A P raw tag j (aa j) (uu j) (vv j)
       n T (pairPos3587 A start (num M j)) (ip j) (ip (j+1)) W F (pairPos3587 A base (num M j)) (H j) (H (j+1))
       (actVAt3595 A P H V val j) hTrace hf ht hj' ha hu hv hval hIn hIp hPay (hCodeHead j (by omega)) huBit' hvBit'
       (hIM j hj') (hMoves j hj') hRows
     rw [←pairPosNumSucc3587 A P start j,actStreamNext3595 tag j hj'] at hf'
     exact hf'
 exact all 6 (by decide)
#print axioms actStreamCode3595
#print axioms actStreamNext3595
#print axioms actualSixActions3595
end ATG.PAResearch.Z3595
