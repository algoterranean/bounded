import SelectedPrep3603
import ActionChain3595
namespace ATG.PAResearch.Z3603
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
noncomputable def selectedRowTime3603(start N d:A.α):A.α:=pairPos3587 A (selectedPrepTime3603 A start N d) (num M 6)
include P in
theorem selectedRowTimeExact3603(start N d:A.α):
 selectedRowTime3603 A P start N d=A.add start (A.add N (A.add (A.add (A.add d d) d) (num M 18))):=by
 unfold selectedRowTime3603
 rw [pairPosNumMul3603 A P,selectedPrepTimeExact3603 A P]
 have h:num M 18=A.add (num M 6) (num M 12):=numAdd2973 A P 6 12
 rw [h];simp only [add_assoc A C]
include P in
theorem selectedPrepCode3603(V:A.α→A.α→A.α)(S N d p:A.α):
 selectedPrepV3603 A P V S N d (num M 3) p=V (num M 3) p:=by
 have h:num M 3≠num M 4:=by intro he;have hh:=numInj2981 A P he;omega
 simp [selectedPrepV3603,destPatch3595,capV3563,CapWritten3563,stateEraseV3603,StateErased3603,h]

-- Real selected row from tag-read state through old state erase, new
-- destination, and actual six source actions. Source movement relations
-- are explicit; no intermediate physical frame or future execution premise.
include P in
theorem actualSelectedRow3603(raw:List Bool)(a0 tu tv:Nat)(aa uu vv:Nat→Nat)
 (n T start W F p S N d:A.α)(ip:Nat→A.α)(H:Nat→A.α→A.α)
 (H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M selectedTag3579) (ip 0) W H0 V)
 (ha:a0≤3)(hInput:inputSymbolI M n (ip 0) (num M a0) F)(hIp:leP A (ip 0) (sc M n))
 (hH3:H0 (num M 3)=p)(hH4:H0 (num M 4)=A.succ (A.add S N))
 (hPay:leP A (selectedRowTime3603 A P start N d) T)
 (hLayout:SkipRowLayout3587 A P V p d tu tv uu vv)
 (hLeft:V (num M 4) S=num M 2)(hOld:∀h,ltP A S h→leP A h (A.add S N)→V (num M 4) h=num M 1)
 (hTerminal:2*tu+tv≠0→d=A.zero)
 (hTag:OTagRows3579 raw)(hErase:OOldStateRows3603 raw)(hDest:ODestRows3595 raw)
 (hHStart:H 0=destHeads3595 A P H0 (actionBase3587 A p d) S)
 (hCodeHead:∀j,j≤6→H j (num M 3)=pairPos3587 A (actionBase3587 A p d) (num M j))
 (hInputs:∀j,j<6→aa j≤3∧inputSymbolI M n (ip j) (num M (aa j)) F∧leP A (ip j) (sc M n))
 (hIM:∀j,j<6→inputMoveI M (ip j) (ip (j+1)) (num M (actIM3595 j (2*uu j+vv j))) (sc M n))
 (hMoves:∀j,j<6→∀k,k<5→moveI M
   (atHead3555 A P (H j) 3 (A.succ (pairPos3587 A (actionBase3587 A p d) (num M j))) (num M k))
   (H (j+1) (num M k)) (num M (actMv3595 j (2*uu j+vv j) k)))
 (hActions:OActionRows3595 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (selectedRowTime3603 A P start N d)
  (num M (actFinal3595 (2*tu+tv))) (ip 6) W (H 6)
  (actVAt3595 A P H (selectedPrepV3603 A P V S N d) (fun j=>2*uu j+vv j) 6):=by
 obtain ⟨hu,hv,ht,hHigh,hLow,hRun,hTerm1,hTerm0,hAct⟩:=hLayout
 have hPrep:leP A (selectedPrepTime3603 A start N d) T:=by
   apply le_trans A C _ _ _ _ hPay
   exact add_ge_left A _ _
 have hf:=actualSelectedPrep3603 A P raw a0 tu tv n T start (ip 0) W F p S N d H0 V
    hTrace hBase ha hu hv ht hInput hIp hH3 hH4 hPrep hHigh hLow hRun hTerm1 hTerm0 hLeft hOld hTerminal hTag hErase hDest
 rw [←hHStart] at hf
 have hAct':∀j,j<6→uu j<2∧vv j<2∧2*uu j+vv j≤2∧
   selectedPrepV3603 A P V S N d (num M 3) (pairPos3587 A (actionBase3587 A p d) (num M j))=num M (uu j)∧
   selectedPrepV3603 A P V S N d (num M 3) (A.succ (pairPos3587 A (actionBase3587 A p d) (num M j)))=num M (vv j):=by
   intro j hj
   rw [selectedPrepCode3603 A P,selectedPrepCode3603 A P];exact hAct j (by omega)
 exact actualSixActions3595 A P raw (2*tu+tv) aa uu vv n T (selectedPrepTime3603 A start N d) W F
    (actionBase3587 A p d) ip H (selectedPrepV3603 A P V S N d) ht hTrace hf hPay hCodeHead hAct' hInputs hIM hMoves hActions
#print axioms selectedRowTimeExact3603
#print axioms selectedPrepCode3603
#print axioms actualSelectedRow3603
end ATG.PAResearch.Z3603
