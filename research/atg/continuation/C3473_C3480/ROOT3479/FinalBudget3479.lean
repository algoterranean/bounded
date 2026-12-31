import WrapperBound3479
import RoundCount3457
namespace ATG.PAResearch.ROOT3479
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3457 ATG.PAResearch.A3465
open ATG.PAResearch.ROOT3471 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3439
open ATG.PAResearch.A3409
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem terminalTimeExact3479(start mx:A.α):
 nextRoundTime A start mx mx = A.add start (A.add (A.mul mx (num M 2)) (num M 3)):=by
 letI : Std.Associative A.add := ⟨add_assoc A C⟩
 letI : Std.Commutative A.add := ⟨add_comm A C⟩
 have htwo:A.mul mx (num M 2)=A.add mx mx:=by
   rw [numSucc2973 A P 1,(C).mulS,numSucc2973 A P 0,(C).mulS,show num M 0=A.zero from rfl,(C).mul0,zero_add A C]
 unfold nextRoundTime roundCountStart
 rw [htwo,numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0,show num M 0=A.zero from rfl]
 simp only [succ_add A C,(C).addS,(C).add0]
 ac_rfl

noncomputable def finalBudget3479(base K₀ mx other:A.α):A.α :=
 A.add (A.add base (A.mul (A.add (wrapperCap3479 A P K₀ mx) other) mx))
 (A.add (A.mul mx (num M 2)) (num M 3))

include P in
theorem terminalWithin3479(start base K₀ mx other:A.α)
 (hs:leP A start (A.add base (A.mul (A.add (wrapperCap3479 A P K₀ mx) other) mx))):
 leP A (nextRoundTime A start mx mx) (finalBudget3479 A P base K₀ mx other):=by
 rw [terminalTimeExact3479 A P]
 unfold finalBudget3479
 exact addMono3479 A P _ _ _ _ hs (le_refl A C _)

-- A uniform potential for all mx actual paid negative-query wrapper segments
-- and all other phases, conditional on the supplied other-phase cost bound,
-- leaves the final real terminal metadata walk paid.
include P in
theorem paidTerminal3479(ρ:A.Env)(q b n T start e W F mx K K₀ U out base other:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hout:leP A out T)
 (hs:leP A start (A.add base (A.mul (A.add (wrapperCap3479 A P K₀ mx) other) mx)))
 (hBudget:leP A (finalBudget3479 A P base K₀ mx other) T)
 (hf:ReboundFrame A P q b n T start (num M 13) (A.succ n) (A.succ mx) mx K U mx out W):
 CountFrame A P q b n T (nextRoundTime A start mx mx) q (A.succ n) (A.succ mx) (A.succ mx) mx K U mx mx out W:=by
 exact nextRoundTerminal A P ρ q b n T start e W F mx K U out ctx
    (le_trans A C _ _ _ (terminalWithin3479 A P _ _ _ _ _ hs) hBudget) hout hf

#print axioms terminalTimeExact3479
#print axioms terminalWithin3479
#print axioms paidTerminal3479
end ATG.PAResearch.ROOT3479
