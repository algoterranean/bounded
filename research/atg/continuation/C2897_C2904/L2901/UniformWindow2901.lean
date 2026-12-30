import NativePrefix2901
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Primrec
set_option maxHeartbeats 1000000

-- A single fixed uniform algorithm can enumerate native pair codes
-- up to sqrt(log n). Stages are chosen so the selected code fits.
def stage2901(k:Nat):Nat:=2^((k+1)*(k+1))
def rawWindow2901(a k:Nat):Nat:=2^((stage2901 k+2)^a+1)

theorem stagePR2901:Nat.Primrec stage2901:=by
  exact Primrec.nat_iff.mp ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
    (const 2) (nat_mul.comp Primrec.succ Primrec.succ))
theorem rawWindowPR2901(a:Nat):Nat.Primrec (rawWindow2901 a):=by
  exact Primrec.nat_iff.mp ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
    (const 2) (Primrec.succ.comp ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
      (nat_add.comp (Primrec.nat_iff.mpr stagePR2901) (const 2)) (const a))))

theorem stageCofinal2901(k:Nat):k≤stage2901 k:=by
  have h: k+1≤(k+1)*(k+1):=by nlinarith
  have H: (k+1)*(k+1)<2^((k+1)*(k+1)):=Nat.lt_two_pow_self
  exact by unfold stage2901;omega

-- Captures any fixed positive coefficient in a quasipolynomial
-- security bound n^(log n / q): the simulation's C(k+1) exponent
-- has q*C*(k+1) ≤ log2 stage for sufficiently large k.
theorem uniformBudget2901(q C k:Nat)(h:q*C≤k+1):
    q*(C*(k+1))≤(k+1)*(k+1):=by
  rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ h

-- Compiler is explicit external ordinary SAT-query simulation.
-- Unlike a nonuniform circuit assumption, UniformSuccess describes
-- ONE fixed uniform inverter's all-image correctness at length n.
theorem uniformFailureMajorant2901 (UniformSuccess:Nat→Prop)(a n0:Nat)
    (hne:¬PNP.Complexity.PeqNP)
    (hard:∀n≥n0,¬UniformSuccess n)
    (compiler:∀e d:Nat,1≤d→
      (∀z:Nat,z<rawWindow2901 a (Nat.pair e d)→¬NumericBad StandardNat StandardNat_PA e d z)→
      UniformSuccess (stage2901 (Nat.pair e d))):
    NativeMajorant2901:=by
  classical
  by_contra hno
  obtain ⟨G,hG⟩:=actual_PR_total_graph (rawWindow2901 a) (rawWindowPR2901 a)
  obtain ⟨e,d,hd,hindex,hwindow⟩:=infiniteRawWindows2901 hne hno G hG n0
  exact hard _ (Nat.le_trans hindex (stageCofinal2901 _)) (compiler e d hd hwindow)

#print axioms stagePR2901
#print axioms rawWindowPR2901
#print axioms stageCofinal2901
#print axioms uniformBudget2901
#print axioms uniformFailureMajorant2901
end ATG.PAResearch.L2781
