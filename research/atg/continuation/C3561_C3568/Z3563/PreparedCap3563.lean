import PreparedLoader3563
import CapFinish3563
namespace ATG.PAResearch.Z3563
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def preparedCapTime3563(start L a:A.α):A.α:=capTime3563 A (copyCleanupTime3563 A start L) a
include P in
theorem preparedCapTimeExact3563(start L a:A.α):
 preparedCapTime3563 A start L a=A.add start (A.add (A.add (A.add (A.add (A.add (A.add L L) L) L) L) (A.add a a)) (num M 13)):=by
 unfold preparedCapTime3563
 rw [capTimeExact3563 A P,copyCleanupTimeExact3563 A P]
 have h:A.add (num M 10) (num M 3)=num M 13:=(numAdd2973 A P 10 3).symm
 rw [add_assoc A C start]
 rw [add_assoc A C (A.add (A.add (A.add (A.add L L) L) L) L)]
 rw [←add_assoc A C (num M 10)]
 rw [add_comm A C (num M 10) (A.add a a)]
 rw [add_assoc A C (A.add a a),h,←add_assoc A C (A.add (A.add (A.add (A.add L L) L) L) L)]
include P in
theorem actualPreparedCap3563(raw:List Bool)(n T start W F L p a:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hInit:Frame3370 A P (num M 2202) (num M 12) n T start (num M eend3539) W H0 V)
 (hPaid:leP A (preparedCapTime3563 A start L a) T)
 (h0:H0 A.zero=A.succ A.zero)(h3:H0 (num M 3)=A.zero)(hCap:H0 (num M 1)=A.succ a)
 (hCounter:∀idx,leP A idx L→V A.zero (A.succ idx)=(if (M).bit idx p then num M 1 else A.zero))
 (hMarked:(M).bit L p)(hRight:V A.zero (A.succ (A.succ L))=num M 2)
 (hLeft:V A.zero A.zero=num M 2)(hCodeLeft:V (num M 3) A.zero=num M 2)
 (hCapLeft:V (num M 1) A.zero=num M 2)
 (hCapRead:∀h,ltP A A.zero h→leP A h a→V (num M 1) h=num M 1)
 (hCapRight:V (num M 1) (A.succ a)=num M 2)
 (hBlank:V (num M 4) (A.succ (A.add (A.succ (H0 (num M 4))) a))=num M 0)
 (hCopy:OCopyRows3539 raw)(hClean:OCleanupRows3555 raw)(hTable:OCapRows3563 raw):
 ∃Hf:A.α→A.α,∃Vf:A.α→A.α→A.α,
 Frame3370 A P (num M 2202) (num M 12) n T (preparedCapTime3563 A start L a) (num M clearCapEnd3563) W Hf Vf∧
 Hf A.zero=A.zero∧Hf (num M 3)=A.zero∧Hf (num M 1)=A.succ a∧Hf (num M 4)=A.add (A.succ (H0 (num M 4))) a∧
 (∀h,leP A h (A.succ (A.succ L))→Vf A.zero h=A.zero)∧
 Vf (num M 3) A.zero=num M 2∧Vf (num M 3) (A.succ L)=num M 2∧
 (∀j idx,ltP A j L→A.add j (A.succ idx)=L→Vf (num M 3) (A.succ j)=(if (M).bit idx p then num M 1 else A.zero))∧
 (∀h,leP A (A.succ (H0 (num M 4))) h→ltP A h (A.add (A.succ (H0 (num M 4))) a)→Vf (num M 4) h=num M 1)∧
 Vf (num M 4) (A.add (A.succ (H0 (num M 4))) a)=num M 2∧
 Vf (num M 4) (A.succ (A.add (A.succ (H0 (num M 4))) a))=A.zero:=by
 let S:=copyCleanupTime3563 A start L
 let base:=A.succ (H0 (num M 4))
 have hPrep:leP A S T:=by
   apply le_trans A C _ _ _ _ hPaid
   rw [preparedCapTime3563,capTimeExact3563 A P];exact add_ge_left A _ _
 obtain ⟨Hc,Vc,hf,h0c,h3c,h1c,h4c,hzero,hEcho,hcl,hcr,hpayload⟩:=
   actualPreparedLoader3563 A P raw n T start W F L p a H0 V hTrace hInit hPrep h0 h3 hCap hCounter hMarked hRight hLeft hCodeLeft hCopy hClean
 have h1z:num M 1≠A.zero:=by intro h;have he:=numInj2981 A P (show num M 1=num M 0 from h);omega
 have h4z:num M 4≠A.zero:=by intro h;have he:=numInj2981 A P (show num M 4=num M 0 from h);omega
 have h1e:num M 1≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
 have h4e:num M 4≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
 have h3e:num M 3≠num M 4:=Ne.symm h4e
 have hC:=actualCapFinish3563 A P raw n T S W F a base Hc Vc hTrace hf h1c h4c hPaid
    (by rw [hEcho _ _ h1z h1e];exact hCapLeft)
    (fun h hh ha=>by rw [hEcho _ _ h1z h1e];exact hCapRead h hh ha)
    (by rw [hEcho _ _ h1z h1e];exact hCapRight)
    (by rw [hEcho _ _ h4z h4e];exact hBlank) hTable
 let Hf:=capHeads3563 A P Hc (A.succ a) (A.add base a)
 let Vf:=capSealedV3563 A P Vc base a
 obtain ⟨hcap,hsep,hstate,hecho⟩:=capSealedBits3563 A P Vc base a
 refine ⟨Hf,Vf,hC,?_,?_,?_,?_,?_,?_,?_,?_,hcap,hsep,hstate⟩
 · simp [Hf,capHeads3563,Ne.symm h1z,Ne.symm h4z,h0c]
 · simp [Hf,capHeads3563,numEq3370 A P,h3c]
 · simp [Hf,capHeads3563]
 · simp [Hf,capHeads3563,numEq3370 A P,base]
 · intro h hh;unfold Vf;rw [hecho _ _ (Ne.symm h4z)];exact hzero h hh
 · unfold Vf;rw [hecho _ _ h3e];exact hcl
 · unfold Vf;rw [hecho _ _ h3e];exact hcr
 · intro j idx hj he;unfold Vf;rw [hecho _ _ h3e];exact hpayload j idx hj he
#print axioms preparedCapTimeExact3563
#print axioms actualPreparedCap3563
end ATG.PAResearch.Z3563
