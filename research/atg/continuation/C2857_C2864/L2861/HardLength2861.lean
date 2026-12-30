import RawCodeBridge2845
import UniformSchema2853
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701
open Primrec
set_option maxHeartbeats 2000000

-- e denotes numeric native code, not bit length. This deliberately
-- overestimates any usual polynomial dependence on the code length.
def budget2861 (C e d:Nat):Nat:=C*(e+d+1)
def logSchedule2861 (C n0 e d:Nat):Nat:=budget2861 C e d+n0+1
def lengthSchedule2861 (C n0 e d:Nat):Nat:=2^(logSchedule2861 C n0 e d)
def rawCut2861 (C n0 a e d:Nat):Nat:=2^((lengthSchedule2861 C n0 e d+2)^a+1)

theorem logSchedulePR2861 (C n0:Nat):Primrec₂ (logSchedule2861 C n0):=by
  exact (Primrec.succ.comp (nat_add.comp
    (nat_mul.comp (const C) (Primrec.succ.comp (nat_add.comp fst snd))) (const n0))).to₂

theorem lengthSchedulePR2861(C n0:Nat):Primrec₂ (lengthSchedule2861 C n0):=
  ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2) (logSchedulePR2861 C n0)).to₂

theorem rawCutPR2861 (C n0 a:Nat):Primrec₂ (rawCut2861 C n0 a):=
  ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2) (Primrec.succ.comp
    ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (nat_add.comp (lengthSchedulePR2861 C n0) (const 2)) (const a)))).to₂

theorem scheduleLogGreater2861(C n0 e d:Nat):budget2861 C e d<logSchedule2861 C n0 e d:=by
  unfold logSchedule2861;omega

theorem scheduleLength2861(C n0 e d:Nat):n0≤lengthSchedule2861 C n0 e d ∧ 1<lengthSchedule2861 C n0 e d:=by
  have h:logSchedule2861 C n0 e d<2^(logSchedule2861 C n0 e d):=Nat.lt_two_pow_self
  exact ⟨by unfold lengthSchedule2861 logSchedule2861 at *; omega,by unfold lengthSchedule2861 logSchedule2861 at *;omega⟩

theorem schedulePowerStrict2861 (C n0 e d:Nat):
    (lengthSchedule2861 C n0 e d)^(budget2861 C e d) <
      (lengthSchedule2861 C n0 e d)^(logSchedule2861 C n0 e d):=
  Nat.pow_lt_pow_right (scheduleLength2861 C n0 e d).2 (scheduleLogGreater2861 C n0 e d)

-- Explicit interface to the *external* hard-language circuit theorem and
-- Cook-reduction/clocked-machine simulation size estimate. The Lean
-- result only composes numerical budgets and actual native Bad.
theorem standardRawCutoff2861 (CircuitSolves:Nat→Nat→Prop)(C n0 a:Nat)
    (hard:∀t≥n0,∀s≤(2^t)^t,¬CircuitSolves (2^t) s)
    (compiler:∀e d:Nat,1≤d→∀t:Nat,n0≤t→
      (∀(z:Nat),z<2^((2^t+2)^a+1)→¬NumericBad StandardNat StandardNat_PA e d z)→
        ∃s,s≤(2^t)^(budget2861 C e d)∧CircuitSolves (2^t) s):
    ∀e d:Nat,1≤d→∃(z:Nat),z<rawCut2861 C n0 a e d∧NumericBad StandardNat StandardNat_PA e d z:=by
  intro e d hd
  let t:=logSchedule2861 C n0 e d
  have ht:n0≤t:=by unfold t logSchedule2861;omega
  by_contra hn
  have hgood:∀(z:Nat),z<2^((2^t+2)^a+1)→¬NumericBad StandardNat StandardNat_PA e d z:=by
    intro z hz hb
    exact hn ⟨z,hz,hb⟩
  obtain ⟨s,hs,hc⟩:=compiler e d hd t ht hgood
  have hlt:=schedulePowerStrict2861 C n0 e d
  exact hard t ht s (Nat.le_trans hs (Nat.le_of_lt hlt)) hc

#print axioms logSchedulePR2861
#print axioms lengthSchedulePR2861
#print axioms rawCutPR2861
#print axioms scheduleLength2861
#print axioms schedulePowerStrict2861
#print axioms standardRawCutoff2861
end ATG.PAResearch.L2781
