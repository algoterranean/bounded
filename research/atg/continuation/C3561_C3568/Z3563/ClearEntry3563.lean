import CapFinish3563
namespace ATG.PAResearch.Z3563
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def capRightErase3563(V:A.α→A.α→A.α)(a:A.α):A.α→A.α→A.α:=
 fun j p=>if j=num M 1∧p=A.succ a then A.zero else V j p
include P in
theorem actualClearEntry3563(raw:List Bool)(n T start W F a:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M 2202) (num M 12) n T start (num M clearCapEnd3563) W H0 V)
 (hi:ltP A start T)(hHead:H0 (num M 1)=A.succ a)(hRead:V (num M 1) (A.succ a)=num M 2)
 (hTable:OCapRows3563 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.succ start) (num M clearCapBack3563) W
 (atHead3555 A P H0 1 a) (capRightErase3563 A P V a):=by
 have he:atHead3555 A P H0 1 (A.succ a)=H0:=by
   funext j;by_cases hj:j=num M 1 <;> simp [atHead3555,hj,hHead]
 have hm:moveI M (A.succ a) a (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 have hMv:laneMoves3555 1 0 4 1=(fun j=>if j=1 then 0 else 1):=by
   funext j;by_cases h:j=1 <;> by_cases h4:j=4 <;> simp [laneMoves3555,h,h4]
 have hf:=laneStep3555 A P raw 2202 12 clearCapEnd3563 1 2 clearCapBack3563 1 0 true (laneMoves3555 1 0 4 1)
   n T start W F H0 (atHead3555 A P H0 1 a) V (by decide) (by decide) (by decide) hTrace hi hBase
   (by rw [hHead];exact hRead) hTable.2.2.2.2.2.1
   (fun j _=>by rw [hMv];simpa [he] using laneHeadMove3555 A P H0 1 0 j _ _ hm)
 have hV:laneV3555 A P H0 V 1 0 true=capRightErase3563 A P V a:=by
   funext j p;by_cases h:j=num M 1
   · subst j;simp [laneV3555,capRightErase3563,hHead,show num M 0=A.zero from rfl]
   · simp [laneV3555,capRightErase3563,h]
 rw [scEq3005 A P,hV] at hf
 exact hf
#print axioms actualClearEntry3563
end ATG.PAResearch.Z3563
