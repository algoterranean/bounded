import PreparedCap3563
import PreparedFrame3571
import InterpreterEntry3571
namespace ATG.PAResearch.Z3571
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def preparedStartTime3571(start L a:A.α):A.α:=entryTime3571 A (preparedCapTime3563 A start L a) a
include P in
theorem preparedStartTimeExact3571(start L a:A.α):
 preparedStartTime3571 A start L a=A.add start (A.add (A.add (A.add (A.add (A.add (A.add L L) L) L) L) (A.add (A.add a a) a)) (num M 15)):=by
 unfold preparedStartTime3571
 rw [entryTimeExact3571 A P,preparedCapTimeExact3563 A P]
 have h:A.add (num M 13) (num M 2)=num M 15:=(numAdd2973 A P 13 2).symm
 let x:=A.add (A.add (A.add (A.add L L) L) L) L
 change A.add (A.add start (A.add (A.add x (A.add a a)) (num M 13))) (A.add a (num M 2))=_
 rw [add_assoc A C start,add_assoc A C (A.add x (A.add a a)),add_assoc A C x (A.add a a)]
 rw [←add_assoc A C (num M 13),add_comm A C (num M 13) a]
 simp only [add_assoc A C]
 rw [h]
 simp only [x,add_assoc A C]

include P in
theorem actualPreparedStart3571(raw:List Bool)(n T start W F L p a:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hInit:Frame3370 A P (num M 2202) (num M 12) n T start (num M eend3539) W H0 V)
 (hPaid:leP A (preparedStartTime3571 A start L a) T)
 (h0:H0 A.zero=A.succ A.zero)(h3:H0 (num M 3)=A.zero)(h2:H0 (num M 2)=A.zero)(hCap:H0 (num M 1)=A.succ a)
 (hCounter:∀idx,leP A idx L→V A.zero (A.succ idx)=(if (M).bit idx p then num M 1 else A.zero))
 (hMarked:(M).bit L p)(hRight:V A.zero (A.succ (A.succ L))=num M 2)
 (hLeft:V A.zero A.zero=num M 2)(hCodeLeft:V (num M 3) A.zero=num M 2)
 (hCapLeft:V (num M 1) A.zero=num M 2)
 (hCapRead:∀h,ltP A A.zero h→leP A h a→V (num M 1) h=num M 1)
 (hCapRight:V (num M 1) (A.succ a)=num M 2)
 (hBlank:V (num M 4) (A.succ (A.add (A.succ (H0 (num M 4))) a))=num M 0)
 (hCopy:OCopyRows3539 raw)(hClean:OCleanupRows3555 raw)(hTable:OCapRows3563 raw)(hEntry:OEntryRows3571 raw):
 ∃Hf:A.α→A.α,∃Vf:A.α→A.α→A.α,
 Frame3370 A P (num M 2202) (num M 12) n T (preparedStartTime3571 A start L a) (num M interpreterStart3563) W Hf Vf∧
 Hf A.zero=A.zero∧Hf (num M 3)=A.zero∧Hf (num M 1)=A.zero∧Hf (num M 2)=A.succ A.zero∧
 Hf (num M 4)=A.add (A.succ (H0 (num M 4))) a∧
 (∀h,leP A h (A.succ (A.succ L))→Vf A.zero h=A.zero)∧
 (∀h,leP A h (A.succ a)→Vf (num M 1) h=A.zero)∧
 Vf (num M 2) A.zero=num M 2∧(∀h,h≠A.zero→Vf (num M 2) h=V (num M 2) h)∧
 Vf (num M 3) A.zero=num M 2∧Vf (num M 3) (A.succ L)=num M 2∧
 (∀j idx,ltP A j L→A.add j (A.succ idx)=L→Vf (num M 3) (A.succ j)=(if (M).bit idx p then num M 1 else A.zero))∧
 (∀h,leP A (A.succ (H0 (num M 4))) h→ltP A h (A.add (A.succ (H0 (num M 4))) a)→Vf (num M 4) h=num M 1)∧
 Vf (num M 4) (A.add (A.succ (H0 (num M 4))) a)=num M 2∧
 Vf (num M 4) (A.succ (A.add (A.succ (H0 (num M 4))) a))=A.zero:=by
 let S:=copyCleanupTime3563 A start L
 let U:=preparedCapTime3563 A start L a
 let base:=A.succ (H0 (num M 4))
 have hU:leP A U T:=by
   apply le_trans A C _ _ _ _ hPaid
   rw [preparedStartTime3571,entryTimeExact3571 A P];exact add_ge_left A _ _
 have hS:leP A S T:=by
   apply le_trans A C _ _ _ _ hU
   change leP A S (preparedCapTime3563 A start L a)
   rw [preparedCapTime3563,capTimeExact3563 A P];exact add_ge_left A _ _
 obtain ⟨Hc,Vc,hf,h0c,h3c,h1c,h4c,h2c,hzero,hEcho,hcl,hcr,hpayload⟩:=
   actualPreparedFrame3571 A P raw n T start W F L p a H0 V hTrace hInit hS h0 h3 hCap hCounter hMarked hRight hLeft hCodeLeft hCopy hClean
 have h1z:num M 1≠A.zero:=by intro h;have he:=numInj2981 A P (show num M 1=num M 0 from h);omega
 have h2z:num M 2≠A.zero:=by intro h;have he:=numInj2981 A P (show num M 2=num M 0 from h);omega
 have h4z:num M 4≠A.zero:=by intro h;have he:=numInj2981 A P (show num M 4=num M 0 from h);omega
 have h1e:num M 1≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
 have h2e:num M 2≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
 have h4e:num M 4≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
 have h12:num M 1≠num M 2:=by intro h;have he:=numInj2981 A P h;omega
 have h14:num M 1≠num M 4:=by intro h;have he:=numInj2981 A P h;omega
 have h24:num M 2≠num M 4:=by intro h;have he:=numInj2981 A P h;omega
 have hC:=actualCapFinish3563 A P raw n T S W F a base Hc Vc hTrace hf h1c h4c hU
    (by rw [hEcho _ _ h1z h1e];exact hCapLeft)
    (fun h hh ha=>by rw [hEcho _ _ h1z h1e];exact hCapRead h hh ha)
    (by rw [hEcho _ _ h1z h1e];exact hCapRight)
    (by rw [hEcho _ _ h4z h4e];exact hBlank) hTable
 let Hs:=capHeads3563 A P Hc (A.succ a) (A.add base a)
 let Vs:=capSealedV3563 A P Vc base a
 obtain ⟨hcap,hsep,hstate,hecho⟩:=capSealedBits3563 A P Vc base a
 have hHs1:Hs (num M 1)=A.succ a:=by simp [Hs,capHeads3563]
 have hHs2:Hs (num M 2)=A.zero:=by simp [Hs,capHeads3563,numEq3370 A P,h2c,h2]
 have hVsLeft:Vs (num M 1) A.zero=num M 2:=by unfold Vs;rw [hecho _ _ h14,hEcho _ _ h1z h1e];exact hCapLeft
 have hVsRight:Vs (num M 1) (A.succ a)=num M 2:=by unfold Vs;rw [hecho _ _ h14,hEcho _ _ h1z h1e];exact hCapRight
 have hVsRead:∀h,ltP A A.zero h→leP A h a→Vs (num M 1) h=num M 1:=by
   intro h hh ha;unfold Vs;rw [hecho _ _ h14,hEcho _ _ h1z h1e];exact hCapRead h hh ha
 have hRun:=actualInterpreterEntry3571 A P raw n T U W F a Hs Vs hTrace hC hPaid hHs1 hHs2 hVsLeft hVsRead hVsRight hTable hEntry
 let Hf:=atHead3555 A P (atHead3555 A P Hs 1 A.zero) 2 (A.succ A.zero)
 let Vf:=interpreterV3571 A P Vs a
 obtain ⟨hcapzero,hout,houtrest,hother⟩:=interpreterVFields3571 A P Vs a
 refine ⟨Hf,Vf,hRun,?_,?_,?_,?_,?_,?_,hcapzero,hout,?_,?_,?_,?_,?_,?_,?_⟩
 · simp [Hf,Hs,atHead3555,capHeads3563,Ne.symm h1z,Ne.symm h2z,Ne.symm h4z,h0c]
 · simp [Hf,Hs,atHead3555,capHeads3563,numEq3370 A P,h3c]
 · simp [Hf,atHead3555,numEq3370 A P]
 · simp [Hf,atHead3555]
 · simp [Hf,Hs,atHead3555,capHeads3563,numEq3370 A P,base]
 · intro h hh;unfold Vf;rw [hother _ _ (Ne.symm h1z) (Ne.symm h2z)];unfold Vs;rw [hecho _ _ (Ne.symm h4z)];exact hzero h hh
 · intro h hh;unfold Vf;rw [houtrest _ hh];unfold Vs;rw [hecho _ _ h24,hEcho _ _ h2z h2e]
 · unfold Vf;rw [hother _ _ (Ne.symm h1e) (Ne.symm h2e)];unfold Vs;rw [hecho _ _ (Ne.symm h4e)];exact hcl
 · unfold Vf;rw [hother _ _ (Ne.symm h1e) (Ne.symm h2e)];unfold Vs;rw [hecho _ _ (Ne.symm h4e)];exact hcr
 · intro j idx hj he;unfold Vf;rw [hother _ _ (Ne.symm h1e) (Ne.symm h2e)];unfold Vs;rw [hecho _ _ (Ne.symm h4e)];exact hpayload j idx hj he
 · intro h hh ha;unfold Vf;rw [hother _ _ (Ne.symm h14) (Ne.symm h24)];exact hcap h hh ha
 · unfold Vf;rw [hother _ _ (Ne.symm h14) (Ne.symm h24)];exact hsep
 · unfold Vf;rw [hother _ _ (Ne.symm h14) (Ne.symm h24)];exact hstate
#print axioms preparedStartTimeExact3571
#print axioms actualPreparedStart3571
end ATG.PAResearch.Z3571
