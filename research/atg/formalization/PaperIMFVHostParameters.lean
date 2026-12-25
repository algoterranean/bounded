import PaperIMFVPathDigit
import GuardedPureGuard
import GuardedAdviceTerminalPullback

/-! The actual source heap's least dyadic size and least host-slot
capacity have genuine named APrograms. The power witnesses are bounded
by twice their numeric argument; no extra numerical advice is introduced. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.BoundedSelectorEval ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.GuardedResourcePrograms ATG.GuardedAdviceTerminalPullback
open ATG.CoordinateResourcePrograms (Value numEnv strEnv)
open PaperI.NativeFormula PaperI.HardNative
open ATGPaperIIITrace ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNExponentStd
noncomputable section
set_option maxHeartbeats 1500000

def mfvBitlenProg (y : AProgram) : AProgram :=
  .select (.add (.var 0) .one) (pureAt cnExp 1 0) (.consN y .nilN) .nilS

theorem mfvBitlenProg_run (G : AdviceSeed) (y : AProgram) (i : Nat) :
    nr G (mfvBitlenProg y) i=bitlen (nr G y i) := by
  let v:=nr G y i
  let N:=numEnv (Value.nums [v])
  let s:=strEnv (Value.strs [])
  change select (.add (.var 0) .one) (pureAt cnExp 1 0) N s=bitlen v
  have hExists : Eval raw N s (.someLE (.add (.var 0) .one) (pureAt cnExp 1 0)) := by
    change ∃ u,u≤v+1 ∧ Eval listModel (push u N) s (pureAt cnExp 1 0)
    refine ⟨bitlen v,?_,?_⟩
    · unfold bitlen;split <;> have := Nat.log2_le_self v <;> omega
    · rw [pureAt_eval,bracket_standard_exact];rfl
  have hc:=select_correct _ _ _ _ hExists
  change Eval listModel (push (select (.add (.var 0) .one) (pureAt cnExp 1 0) N s) N) s _ at hc
  rw [pureAt_eval,bracket_standard_exact] at hc
  exact hc

def mfvPowerProg (h cap : AProgram) : AProgram :=
  .select (.var 1) (GraphAt cnExp (free 1) (free 0) 0) (.consN h (.consN cap .nilN)) .nilS

theorem mfvPowerProg_run (G : AdviceSeed) (h cap : AProgram) (i : Nat)
    (hb:2^(nr G h i)≤nr G cap i) : nr G (mfvPowerProg h cap) i=2^(nr G h i) := by
  let H:=nr G h i
  let C:=nr G cap i
  let N:=numEnv (Value.nums [H,C])
  let s:=strEnv (Value.strs [])
  change select (.var 1) (GraphAt cnExp (free 1) (free 0) 0) N s=2^H
  have hExists : Eval raw N s (.someLE (.var 1) (GraphAt cnExp (free 1) (free 0) 0)) := by
    change ∃ u,u≤C∧Eval listModel (push u N) s (GraphAt cnExp (free 1) (free 0) 0)
    refine ⟨2^H,hb,?_⟩
    apply (graphAt_eval _ _ _ _ _ _ _).mpr
    exact (cnExp_standard_exact H _ s).mpr rfl
  have hc:=select_correct _ _ _ _ hExists
  change Eval listModel (push (select (.var 1) (GraphAt cnExp (free 1) (free 0) 0) N s) N) s _ at hc
  have hrel:Rel listModel cnExp s H (select (.var 1) (GraphAt cnExp (free 1) (free 0) 0) N s):=(graphAt_eval _ _ _ _ _ _ _).mp hc
  exact (cnExp_standard_exact _ _ _).mp hrel

def hostHeightProg (q : Nat) (t : AProgram) :=
  mfvBitlenProg (.mul (.add t .one) (numeralProg q))
def sourceHeightProg (t : AProgram) := mfvBitlenProg (predProg t)
def sourcePowerProg (t : AProgram) :=
  mfvPowerProg (sourceHeightProg t) (.mul (numeralProg 2) (.add t .one))
def hostPowerProg (q : Nat) (t : AProgram) :=
  mfvPowerProg (hostHeightProg q t) (.mul (numeralProg 2) (.add (.mul (.add t .one) (numeralProg q)) .one))
def leafCountProg (q : Nat) (t : AProgram) : AProgram :=
  .mul (hostPowerProg q t) (.mul (sourcePowerProg t) (.mul (sourcePowerProg t) (sourcePowerProg t)))

theorem bitlen_pred_size (t : Nat) : t≤2^(bitlen (t-1))∧2^(bitlen (t-1))≤2*(t+1) := by
  by_cases h:t≤1
  · have he:t-1=0:=by omega
    rw [he];simp [bitlen];omega
  · have hb:=bitlen_bracket (z:=t-1) (by omega)
    omega

theorem bitlen_size (t : Nat) : t<2^(bitlen t)∧2^(bitlen t)≤2*(t+1) := by
  by_cases h:t=0
  · subst t;decide
  · have hb:=bitlen_bracket (Nat.pos_of_ne_zero h);omega

theorem sourceHeightProg_run (G : AdviceSeed) (t : AProgram) (i : Nat) :
    nr G (sourceHeightProg t) i=bitlen (nr G t i-1) := by
  rw [sourceHeightProg,mfvBitlenProg_run,predProg_run]

theorem hostHeightProg_run (G : AdviceSeed) (q : Nat) (t : AProgram) (i : Nat) :
    nr G (hostHeightProg q t) i=bitlen ((nr G t i+1)*q) := by
  rw [hostHeightProg,mfvBitlenProg_run]
  change bitlen ((nr G t i+1)*nr G (numeralProg q) i)=_
  rw [numeralProg_run]

theorem sourcePowerProg_run (G : AdviceSeed) (t : AProgram) (i : Nat) :
    nr G (sourcePowerProg t) i=2^(bitlen (nr G t i-1)) := by
  unfold sourcePowerProg
  rw [mfvPowerProg_run,sourceHeightProg_run]
  rw [sourceHeightProg_run]
  change 2^(bitlen (nr G t i-1))≤nr G (numeralProg 2) i*(nr G t i+1)
  rw [numeralProg_run]
  exact (bitlen_pred_size _).2

theorem hostPowerProg_run (G : AdviceSeed) (q : Nat) (t : AProgram) (i : Nat) :
    nr G (hostPowerProg q t) i=2^(bitlen ((nr G t i+1)*q)) := by
  unfold hostPowerProg
  rw [mfvPowerProg_run,hostHeightProg_run]
  rw [hostHeightProg_run]
  change 2^(bitlen ((nr G t i+1)*q))≤nr G (numeralProg 2) i*((nr G t i+1)*nr G (numeralProg q) i+1)
  simp only [numeralProg_run]
  exact (bitlen_size _).2

theorem leafCountProg_run (G : AdviceSeed) (q : Nat) (t : AProgram) (i : Nat) :
    nr G (leafCountProg q t) i=2^(3*bitlen (nr G t i-1)+bitlen ((nr G t i+1)*q)) := by
  change nr G (hostPowerProg q t) i*(nr G (sourcePowerProg t) i*(nr G (sourcePowerProg t) i*nr G (sourcePowerProg t) i))=_
  rw [hostPowerProg_run,sourcePowerProg_run,host_leaf_count];ring

#print axioms mfvBitlenProg_run
#print axioms mfvPowerProg_run
#print axioms bitlen_pred_size
#print axioms bitlen_size
#print axioms sourceHeightProg_run
#print axioms hostHeightProg_run
#print axioms sourcePowerProg_run
#print axioms hostPowerProg_run
#print axioms leafCountProg_run
end
end PaperI.MFV
