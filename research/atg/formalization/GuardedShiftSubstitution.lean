import GuardedDualCheckedFamily
import GuardedFamilyLower

/-! Rev941 joint mixed-prime omission: literal mixed gate substitution
of hardwired one-coordinate Boolean shift bits. No higher-arity
truth-table gate is introduced. -/
namespace ATG.GuardedGateCompiler
noncomputable section

def substMG (R : Nat→Nat→MG) : MG→MG
  | .const b => .const b
  | .read j i => R j i
  | .neg g => .neg (substMG R g)
  | .all k f => .all k (fun i=>substMG R (f i))
  | .any k f => .any k (fun i=>substMG R (f i))
  | .mod a k f => .mod a k (fun i=>substMG R (f i))
  | .table k g f => .table k g (fun i=>substMG R (f i))

theorem substMG_correct (m : Nat) (X : Nat→Nat→Prop) (R : Nat→Nat→MG) (g : MG) :
    holds m X (substMG R g) ↔ holds m (fun j i=>holds m X (R j i)) g := by
  classical
  induction g with
  | const | read => rfl
  | neg g ih => exact not_congr ih
  | all k f ih => exact forall_congr' ih
  | any k f ih => exact exists_congr ih
  | mod a k f ih =>
    simp only [substMG,holds]
    have he : Finset.univ.filter (fun i : Fin k=>holds m X (substMG R (f i))) =
        Finset.univ.filter (fun i : Fin k=>holds m (fun j i=>holds m X (R j i)) (f i)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ih i
    rw [he]
  | table k h f ih =>
    simp only [substMG,holds]
    have he : (fun i : Fin k=>decide (holds m X (substMG R (f i)))) =
        (fun i : Fin k=>decide (holds m (fun j i=>holds m X (R j i)) (f i))) := by
      funext i
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact ih i)
    rw [he]

theorem substMG_depth (R : Nat→Nat→MG) (e : Nat)
    (hR : ∀ j i,depthBound e (R j i)) : ∀ d g,
    depthBound d g→depthBound (e+d) (substMG R g) := by
  intro d
  induction d with
  | zero =>
    intro g hg
    cases g with
    | const b => cases e <;> trivial
    | read j i => exact hR j i
    | neg | all | any | mod | table => exact False.elim hg
  | succ d ih =>
    intro g hg
    cases g with
    | const => trivial
    | read j i => exact depth_le (by omega : e≤e+d+1) _ (hR j i)
    | neg g => exact ih g hg
    | all k f | any k f | mod a k f | table k a f =>
      intro i; exact ih (f i) (hg i)

theorem substMG_fan (R : Nat→Nat→MG) (C : Nat)
    (hR : ∀ j i,fanBound C (R j i)) (g : MG) :
    fanBound C g→fanBound C (substMG R g) := by
  induction g with
  | const => intro _; trivial
  | read j i => intro _; exact hR j i
  | neg g ih => intro h; exact ⟨h.1,ih h.2⟩
  | all k f ih | any k f ih | mod a k f ih | table k a f ih =>
    intro h; exact ⟨h.1,fun i=>ih i (h.2 i)⟩

theorem substMG_small (R : Nat→Nat→MG) (H : Nat)
    (hR : ∀ j i,smallBound H (R j i)) (g : MG) :
    smallBound H g→smallBound H (substMG R g) := by
  induction g with
  | const => intro _; trivial
  | read j i => intro _; exact hR j i
  | neg g ih => exact ih
  | all k f ih | any k f ih | mod a k f ih =>
    intro h i; exact ih i (h i)
  | table k a f ih => intro h; exact ⟨h.1,fun i=>ih i (h.2 i)⟩

/-- A hardwired one-input Boolean truth table is a constant, read or
negated read. It adds at most one depth and NO small gate arity. -/
def unaryGate (i : Nat) (a b : Bool) : MG :=
  if a=b then .const a else if b then .read 0 i else .neg (.read 0 i)

theorem unaryGate_correct (m : Nat) (X : Nat→Nat→Prop) (i : Nat)
    (a b : Bool) (v : Bool) (hv : X 0 i↔v=true) :
    holds m X (unaryGate i a b) ↔ (if v then b else a)=true := by
  cases a <;> cases b <;> cases v <;> simp_all [unaryGate,holds]

theorem unaryGate_depth (i : Nat) (a b : Bool) : depthBound 1 (unaryGate i a b) := by
  cases a <;> cases b <;> trivial

theorem unaryGate_fan (i : Nat) (a b : Bool) (K : Nat) (hK : 1≤K) :
    fanBound K (unaryGate i a b) := by
  cases a <;> cases b <;> simp [unaryGate,fanBound,hK]

theorem unaryGate_small (i : Nat) (a b : Bool) (H : Nat) :
    smallBound H (unaryGate i a b) := by
  cases a <;> cases b <;> trivial

#print axioms substMG_correct
#print axioms substMG_depth
#print axioms substMG_fan
#print axioms substMG_small
#print axioms unaryGate_correct
#print axioms unaryGate_depth
#print axioms unaryGate_fan
#print axioms unaryGate_small
end
end ATG.GuardedGateCompiler
