import PaperIPMMUnionSwitching
import PaperIPMMNativeLink

/-! Literal MG decomposition, no truth-table fan expansion. Every parent
uses one family for AND/OR, one for unary/leaf, or H+1 padded output
children for a bounded table gate. The same B bounds ordinary fan-in. -/
namespace PaperI.PMM
open ATG.GuardedGateCompiler
open PaperI.HardNative
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def gateArity : MG→Nat
  | .const _ | .read _ _ | .neg _=>1
  | .all a _ | .any a _ | .mod _ a _ | .table a _ _=>a

def gateChild (g : MG) (i : Fin (gateArity g)) : MG :=
  match g with
  | .const b=>.const b
  | .read j v=>.read j v
  | .neg a=>a
  | .all _ f | .any _ f | .mod _ _ f | .table _ _ f=>f i

def gateChildPad (B : Nat) (g : MG) (i : Fin B) : MG :=
  if h:i.val<gateArity g then gateChild g ⟨i.val,h⟩ else .const false

theorem gateArity_bound (g : MG) (B : Nat) (hb:1≤B) (hf:fanBound B g) : gateArity g≤B := by
  cases g <;> simp [gateArity,fanBound] at * <;> omega

theorem gateChild_depth (g : MG) (d : Nat) (hd:depthBound (d+1) g) (i : Fin (gateArity g)) :
    depthBound d (gateChild g i) := by
  cases g <;> simp [gateChild,depthBound] at * <;> first | exact hd | exact hd i | cases d <;> trivial

theorem gateChild_fan (g : MG) (B : Nat) (h:fanBound B g) (i : Fin (gateArity g)) :
    fanBound B (gateChild g i) := by cases g <;> simp [gateChild,fanBound] at * <;> first | exact h.2 | exact h.2 i | trivial

theorem gateChild_small (g : MG) (H : Nat) (h:smallBound H g) (i : Fin (gateArity g)) :
    smallBound H (gateChild g i) := by cases g <;> simp [gateChild,smallBound] at * <;> first | exact h | exact h i | exact h.2 i | trivial

theorem gateChild_noMod (g : MG) (h:noMod g) (i : Fin (gateArity g)) :
    noMod (gateChild g i) := by cases g <;> simp [gateChild,noMod] at * <;> first | exact h | exact h i | contradiction | trivial

theorem gateChildPad_bounds (g : MG) (B H d : Nat)
    (hd:depthBound (d+1) g) (hf:fanBound B g) (hs:smallBound H g) (hm:noMod g) (i : Fin B) :
    depthBound d (gateChildPad B g i)∧fanBound B (gateChildPad B g i)∧smallBound H (gateChildPad B g i)∧noMod (gateChildPad B g i) := by
  unfold gateChildPad
  split
  · exact ⟨gateChild_depth g d hd _,gateChild_fan g B hf _,gateChild_small g H hs _,gateChild_noMod g hm _⟩
  · exact ⟨by cases d <;> trivial,trivial,trivial,trivial⟩

#print axioms gateArity_bound
#print axioms gateChild_depth
#print axioms gateChild_fan
#print axioms gateChild_small
#print axioms gateChild_noMod
#print axioms gateChildPad_bounds
end
end PaperI.PMM
