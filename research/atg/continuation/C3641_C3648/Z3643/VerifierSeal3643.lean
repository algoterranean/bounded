import OutScan3643
import Boundary3643
namespace ATG.PAResearch.Z3643
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3379 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3627
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 1400000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def OVerifierSealRows3643(raw:List Bool):Prop:=
 (∀a,a≤3→StdLaneRow3579 raw 2202 12 1191 a 2 0 1194 2 2 true (fun j=>if j=2 then 0 else 1))∧
 (∀a tr,a≤3→tr≤1→StdLaneRow3579 raw 2202 12 1194 a 2 tr 1194 2 0 false (fun j=>if j=2 then 0 else 1))∧
 (∀a,a≤3→StdLaneRow3579 raw 2202 12 1194 a 2 2 1197 2 0 false (fun _=>1))
noncomputable def sealedOutputV3643(V:A.α→A.α→A.α)(old:A.α):A.α→A.α→A.α:=
 fun j p=>if j=num M 2∧p=A.succ old then num M 2 else V j p

-- Actual native verifier entry: seal the source-produced output,
-- rewind through its arbitrary internal length, land at left marker,
-- then enter input-rewind state1197. No SAT correctness claimed.
include P in
theorem actualVerifierSeal3643(raw:List Bool)(q b n U i J old T t ip W F:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hF:Frame3378 A P (num M 2202) (num M 12) n T t (num M 1191) ip W H V)
 (hOut:SourceOutMap3627 A P q b n U i old J V)(hHead:H (num M 2)=A.succ old)
 (hip:leP A ip (sc M n))(hPay:leP A (A.succ (A.add (A.succ t) old)) T)
 (hRows:OVerifierSealRows3643 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (A.succ (A.add (A.succ t) old)) (num M 1197) ip W
  (atHead3555 A P H 2 A.zero) (sealedOutputV3643 A P V old):=by
 obtain ⟨a,ha,hIn⟩:=inputSymbolTotal3237 A P n ip F (by simpa [scEq3005 A P] using hip)
 obtain ⟨a0,ha0,he⟩:=finiteIndex2973 A P a 3 ha
 subst a
 have hi:ltP A t T:=lt_le_trans A C _ _ _ (lt_self_succ A C _)
   (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ ((succ_le_lt A C _ _).mp hPay)))
 have hm:moveI M (A.succ old) old (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 have hNoop:atHead3555 A P H 2 (A.succ old)=H:=by rw [←hHead];exact pairHeadNoop3587 A P H 2
 have hBlank:V (num M 2) (H (num M 2))=num M 0:=by rw [hHead];exact hOut.2.2.2.2 old (le_refl A C _)
 have hf:=laneStep3579 A P raw 2202 12 1191 a0 2 0 1194 2 2 true (fun j=>if j=2 then 0 else 1)
   n T t ip W F H (atHead3555 A P H 2 old) V (by decide) (by decide) (by decide)
   hTrace hi hF hIn hip hBlank (hRows.1 a0 ha0)
   (fun j _=>by have hh:=laneHeadMove3555 A P H 2 0 j _ _ hm;rw [hNoop] at hh;exact hh)
 have heV:laneV3555 A P H V 2 2 true=sealedOutputV3643 A P V old:=by
   funext j p;by_cases hj:j=num M 2
   · subst j;simp [laneV3555,sealedOutputV3643,hHead]
   · simp [laneV3555,sealedOutputV3643,hj]
 rw [scEq3005 A P,heV] at hf
 have hs:=actualOutEcho3643 A P false raw 2202 12 1194 a0 n T (A.succ t) ip W F old old A.zero
   (atHead3555 A P H 2 old) (sealedOutputV3643 A P V old) (by decide) hTrace hf hIn hip (by simp [atHead3555])
   (lt_le A _ _ ((succ_le_lt A C _ _).mp hPay)) ((C).add0 _)
   (by intro k h hk he
       have hn:h≠A.zero:=by intro hz;rw [hz,(C).add0] at he;rw [he] at hk;exact lt_irrefl A C _ hk
       obtain ⟨j,hj⟩:=(zero_or_succ A C h).resolve_left hn
       subst h
       have hle:leP A (A.succ j) old:=by rw [←he];exact add_ge_right A C _ _
       have hjlt:ltP A j old:=(succ_le_lt A C _ _).mp hle
       have hne:A.succ j≠A.succ old:=fun he=>lt_irrefl A C _ (((C).inj _ _ he) ▸ hjlt)
       refine ⟨hn,?_⟩
       rw [sealedOutputV3643,if_neg (fun h=>hne h.2),hOut.2.2.2.1 j hjlt]
       by_cases hbit:(M).bit (sOutBit M q b n U i j) J
       · exact Or.inr (by simp [hbit])
       · exact Or.inl (by simp [hbit,show num M 0=A.zero from rfl]))
   (fun tr htr=>hRows.2.1 a0 tr ha0 htr)
 rw [pairHeadMerge3587 A P] at hs
 have hMarker:sealedOutputV3643 A P V old (num M 2) A.zero=num M 2:=by
   have hn:A.zero≠A.succ old:=fun he=>(C).noZero _ he.symm
   simpa [sealedOutputV3643,hn] using hOut.2.2.1
 have hg:=laneStep3579 A P raw 2202 12 1194 a0 2 2 1197 2 0 false (fun _=>1)
   n T (A.add (A.succ t) old) ip W F _ _ (sealedOutputV3643 A P V old)
   (by decide) (by decide) (by decide) hTrace ((succ_le_lt A C _ _).mp hPay) hs hIn hip
   (by simpa [atHead3555] using hMarker) (hRows.2.2 a0 ha0)
   (fun j _=>Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
 simpa [scEq3005 A P,laneV3555] using hg
#print axioms actualVerifierSeal3643
end ATG.PAResearch.Z3643
