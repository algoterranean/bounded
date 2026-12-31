import ActualStateErase3603
import DestSelected3595
import SkipLayoutBundle3603
namespace ATG.PAResearch.Z3603
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def selectedEraseEnd3603(start N:A.α):A.α:=A.succ (A.add (A.succ (A.succ start)) N)
def selectedPrepTime3603(start N d:A.α):A.α:=liveDestTime3595 A (selectedEraseEnd3603 A start N) d
noncomputable def selectedPrepV3603(V:A.α→A.α→A.α)(S N d:A.α):A.α→A.α→A.α:=
 destPatch3595 A P (capV3563 A P (stateEraseV3603 A P V S (A.add S N)) (A.succ S) d) (A.succ (A.add S d)) 0
include P in
theorem selectedPrepTimeExact3603(start N d:A.α):
 selectedPrepTime3603 A start N d=A.add start (A.add N (A.add (A.add (A.add d d) d) (num M 6))):=by
 unfold selectedPrepTime3603 selectedEraseEnd3603
 rw [liveDestTimeExact3595 A P]
 have h:num M 6=A.succ (A.succ (A.succ (num M 3))):=by rw [numSucc2973 A P 5,numSucc2973 A P 4,numSucc2973 A P 3]
 rw [h]
 simp only [succ_add A C,(C).addS,add_assoc A C]
-- Complete actual selected tag read + arbitrary old state erase + actual
-- selected destination construction and rewind to action0.  Handles
-- every original tag; terminal rows must have zero unary destination.
include P in
theorem actualSelectedPrep3603(raw:List Bool)(a0 tu tv:Nat)(n T start ip W F p S N d:A.α)
 (H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M selectedTag3579) ip W H0 V)
 (ha:a0≤3)(hu:tu<2)(hv:tv<2)(ht:2*tu+tv≤2)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH3:H0 (num M 3)=p)(hH4:H0 (num M 4)=A.succ (A.add S N))
 (hPay:leP A (selectedPrepTime3603 A start N d) T)
 (hHigh:V (num M 3) p=num M tu)(hLow:V (num M 3) (A.succ p)=num M tv)
 (hRead:∀k,ltP A k d→V (num M 3) (pairPos3587 A (afterTag3587 A p) k)=num M 0∧
    V (num M 3) (A.succ (pairPos3587 A (afterTag3587 A p) k))=num M 1)
 (hTerm1:V (num M 3) (afterDest3587 A p d)=num M 1)
 (hTerm0:V (num M 3) (A.succ (afterDest3587 A p d))=num M 0)
 (hLeft:V (num M 4) S=num M 2)(hOld:∀h,ltP A S h→leP A h (A.add S N)→V (num M 4) h=num M 1)
 (hTerminal:2*tu+tv≠0→d=A.zero)
 (hTag:OTagRows3579 raw)(hErase:OOldStateRows3603 raw)(hDest:ODestRows3595 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (selectedPrepTime3603 A start N d) (num M (actRead3595 (2*tu+tv) 0)) ip W
 (destHeads3595 A P H0 (actionBase3587 A p d) S) (selectedPrepV3603 A P V S N d):=by
 let t1:=A.succ (A.succ start)
 let t2:=selectedEraseEnd3603 A start N
 let H1:=atHead3555 A P (atHead3555 A P H0 3 (afterTag3587 A p)) 4 (A.add S N)
 let H2:=atHead3555 A P H1 4 (A.succ S)
 let V2:=stateEraseV3603 A P V S (A.add S N)
 have h2:leP A t2 T:=by
   apply le_trans A C _ _ _ _ hPay
   rw [selectedPrepTime3603,liveDestTimeExact3595 A P];exact add_ge_left A _ _
 have h1:leP A t1 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ ((succ_le_lt A C _ _).mp h2))
 have hf1:=actualTagRead3579 A P raw a0 tu tv n T start ip W F p (A.add S N) H0 V
   hTrace hBase ha hu hv ht hInput hIp h1 hH3 hH4 hHigh hLow hTag
 have hf2:=actualOldStateErase3603 A P raw (2*tu+tv) a0 n T t1 ip W F S N H1 V
   hTrace hf1 ht ha hInput hIp (by simp [H1,atHead3555]) h2 hLeft hOld hErase
 have hH2:H2 (num M 3)=afterTag3587 A p:=by simp [H2,H1,atHead3555,numEq3370 A P]
 have hH2':H2 (num M 4)=A.succ S:=by simp [H2,atHead3555]
 have hne:num M 3≠num M 4:=by intro h;have he:=numInj2981 A P h;omega
 have hecho:∀j,V2 (num M 3) j=V (num M 3) j:=by intro j;simp [V2,stateEraseV3603,StateErased3603,hne]
 have hRead':∀k,ltP A k d→V2 (num M 3) (pairPos3587 A (afterTag3587 A p) k)=num M 0∧
    V2 (num M 3) (A.succ (pairPos3587 A (afterTag3587 A p) k))=num M 1:=by
   intro k hk;rw [hecho,hecho];exact hRead k hk
 have hTerm1':V2 (num M 3) (afterDest3587 A p d)=num M 1:=by rw [hecho];exact hTerm1
 have hTerm0':V2 (num M 3) (A.succ (afterDest3587 A p d))=num M 0:=by rw [hecho];exact hTerm0
 have hn:¬StateErased3603 A P (num M 4) S S (A.add S N):=fun h=>lt_irrefl A C _ h.2.1
 have hL:V2 (num M 4) S=num M 2:=by simpa [V2,stateEraseV3603,hn] using hLeft
 have hHeads(x y:A.α):destHeads3595 A P H2 x y=destHeads3595 A P H0 x y:=by
   funext j
   by_cases h3:j=num M 3
   · subst j;simp [destHeads3595]
   · by_cases h4:j=num M 4
     · subst j;simp [destHeads3595,h3]
     · simp [H2,H1,destHeads3595,atHead3555,h3,h4]
 by_cases hTag0:2*tu+tv=0
 · rw [hTag0] at hf2 ⊢
   have hf3:=actualLiveDest3595 A P raw a0 n T t2 ip W F (afterTag3587 A p) S d H2 V2
     hTrace hf2 ha hInput hIp hH2 hH2' hPay hRead' hTerm1' hTerm0' hL hDest
   rw [hHeads] at hf3
   exact hf3
 · have hdz:=hTerminal hTag0
   subst d
   have hPay':leP A (destFinishTime3595 A t2 A.zero) T:=by
     simpa [selectedPrepTime3603,liveDestTime3595,pairPosZero3587 A P] using hPay
   rw [afterDest3587,pairPosZero3587 A P] at hTerm1' hTerm0'
   have hf3:=actualDestFinish3595 A P raw (2*tu+tv) a0 n T t2 ip W F (afterTag3587 A p) S A.zero H2 V2
      hTrace hf2 ht ha hInput hIp hPay' hH2 (by simpa [(C).add0] using hH2') hTerm1' hTerm0' hL
      (fun h hh ha=>False.elim (lt_not_le A C _ _ hh (by simpa [(C).add0] using ha))) hDest
   have he:atHead3555 A P (atHead3555 A P H2 3 (A.succ (A.succ (afterTag3587 A p)))) 4 S=
     destHeads3595 A P H0 (actionBase3587 A p A.zero) S:=by
     unfold H2 H1
     rw [actionBase3587,afterDest3587,pairPosZero3587 A P]
     funext j
     by_cases h3:j=num M 3
     · subst j;simp [atHead3555,destHeads3595,numEq3370 A P,afterTag3587]
     · by_cases h4:j=num M 4
       · subst j;simp [atHead3555,destHeads3595,numEq3370 A P]
       · simp [atHead3555,destHeads3595,h3,h4]
   rw [he] at hf3
   simpa [selectedPrepTime3603,liveDestTime3595,pairPosZero3587 A P,selectedPrepV3603,capVZero3563 A P,V2,(C).add0] using hf3
#print axioms selectedPrepTimeExact3603
#print axioms actualSelectedPrep3603
end ATG.PAResearch.Z3603
