import CodeScan3611
import TokenPair3587
namespace ATG.PAResearch.Z3611
open ATG.PAResearch.Z3579 ATG.PAResearch.Z3587
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3571
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def rewRows3611(raw:List Bool):Prop:=
 (∀a u,a≤3→u≤2→StdLaneRow3579 raw 2202 12 1190 a 3 u 1193 3 0 false (fun j=>if j=3 then 0 else 1))∧
 (∀a u,a≤3→u≤1→StdLaneRow3579 raw 2202 12 1193 a 3 u 1193 3 0 false (fun j=>if j=3 then 0 else 1))∧
 (∀a,a≤3→StdLaneRow3579 raw 2202 12 1193 a 3 2 182 3 0 false (fun _=>1))

-- A genuine live selected-row route, including the case where the old
-- code head is on the terminal code sentinel. All cells remain unchanged.
include P in
theorem actualRewindCode3611(raw:List Bool)(a0 u:Nat)
 (n T start ip W F L:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hf:Frame3378 A P (num M 2202) (num M 12) n T start (num M 1190) ip W H V)
 (ha:a0≤3)(hu:u≤2)(hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hHead:H (num M 3)=A.succ L)(hCur:V (num M 3) (A.succ L)=num M u)
 (hRead:∀h,ltP A A.zero h→leP A h L→(V (num M 3) h=num M 0∨V (num M 3) h=num M 1))
 (hMarker:V (num M 3) A.zero=num M 2)
 (hPay:leP A (A.succ (A.add (A.succ start) L)) T)
 (hRows:rewRows3611 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (A.succ (A.add (A.succ start) L)) (num M 182) ip W
  (atHead3555 A P H 3 A.zero) V:=by
 have hi:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ ((succ_le_lt A C _ _).mp hPay)))
 have he:atHead3555 A P H 3 (A.succ L)=H:=by rw [←hHead];exact pairHeadNoop3587 A P H 3
 have hm:moveI M (A.succ L) L (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 have h1:=laneStep3579 A P raw 2202 12 1190 a0 3 u 1193 3 0 false (fun j=>if j=3 then 0 else 1)
   n T start ip W F H (atHead3555 A P H 3 L) V (by decide) (by decide) (by decide) hTrace hi hf hInput hIp
   (by rw [hHead];exact hCur) (hRows.1 a0 u ha hu)
   (fun j _=>by have hh:=laneHeadMove3555 A P H 3 0 j _ _ hm;rw [he] at hh;exact hh)
 have h1':Frame3378 A P (num M 2202) (num M 12) n T (A.succ start) (num M 1193) ip W (atHead3555 A P H 3 L) V:=by
   simpa [scEq3005 A P,laneV3555] using h1
 have h2:=actualCodeEcho3611 A P false raw 2202 12 1193 a0 n T (A.succ start) ip W F L L A.zero
   (atHead3555 A P H 3 L) V (by decide) hTrace h1' hInput hIp (by simp [atHead3555])
   (lt_le A _ _ ((succ_le_lt A C _ _).mp hPay)) (by exact (C).add0 _)
   (by
     intro k h hk he
     have hp:ltP A A.zero h:=by
       have hn:h≠A.zero:=by intro hz;rw [hz,(C).add0] at he;rw [he] at hk;exact lt_irrefl A C _ hk
       exact ((le_lt_or_eq A C _ _).mp (zero_le A C h)).resolve_right (fun hz=>hn hz.symm)
     exact ⟨fun hz=>lt_not_le A C _ _ hp (by rw [hz];exact le_refl A C _),hRead h hp (by rw [←he];exact add_ge_right A C _ _)⟩)
   (fun tr htr=>hRows.2.1 a0 tr ha htr)
 rw [pairHeadMerge3587 A P] at h2
 have h3:=laneStep3579 A P raw 2202 12 1193 a0 3 2 182 3 0 false (fun _=>1)
   n T (A.add (A.succ start) L) ip W F (atHead3555 A P H 3 A.zero) (atHead3555 A P H 3 A.zero) V
   (by decide) (by decide) (by decide) hTrace ((succ_le_lt A C _ _).mp hPay) h2 hInput hIp
   (by simpa [atHead3555] using hMarker) (hRows.2.2 a0 ha)
   (fun j _=>Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
 simpa [scEq3005 A P,laneV3555] using h3
#print axioms actualRewindCode3611
end ATG.PAResearch.Z3611
