import Boundary3643
import ClockTimeout3579
namespace ATG.PAResearch.Z3643
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3362 ATG.PAResearch.L3378 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3635
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 1200000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem clockImageExhausted3643(V:A.α→A.α→A.α)(base cap x:A.α)
 (h:ClockImage3643 A P V base cap cap x):
 x=base∧V (num M 4) base=num M 2∧
 (∀j,ltP A base j→leP A j (A.add base cap)→V (num M 4) j=A.zero)∧
 V (num M 4) (A.succ (A.add base cap))=num M 2:=by
 have he:x=base:=by
   apply add_cancel_left A C _ _ cap
   rw [add_comm A C cap x,add_comm A C cap base,h.1]
 exact ⟨he,h.2.2.1,fun j hj hj'=>h.2.2.2.2.2 j (he.symm ▸ hj) hj',h.2.2.2.1⟩
include P in
theorem actualBoundaryTimeout3643(raw:List Bool)(q b n U e J T t W N ip old base cap x L p F:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (hB:MacroBoundary3643 A P q b n U cap e J T t W N ip old base cap x L p H V)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hPay:leP A (timeoutTime3579 A t cap) T)(hClock:OClockRows3579 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (timeoutTime3579 A t cap) (num M clockTimeout3579) ip W (atHead3555 A P H 4 base) V:=by
 obtain ⟨_,hLeft,hZero,hRight⟩:=clockImageExhausted3643 A P V base cap x hB.clock
 obtain ⟨a,ha,hInput⟩:=inputSymbolTotal3237 A P n ip F (by simpa [scEq3005 A P] using hB.hip)
 obtain ⟨an,han,he⟩:=finiteIndex2973 A P a 3 ha
 subst a
 exact actualClockTimeout3579 A P raw an n T t ip W F base cap H V hTrace hB.physical han hInput hB.hip hPay hB.head4 hRight hLeft hZero hClock
#print axioms clockImageExhausted3643
#print axioms actualBoundaryTimeout3643
end ATG.PAResearch.Z3643
