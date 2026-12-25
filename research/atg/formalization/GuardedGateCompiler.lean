import BoundedCircuitComposition
import CoordinateResourcePrograms

/-! Finite variable-fanin mixed gate syntax. Ordinary bounded-formula
circuits are substituted into actual earlier mixed gates. The new modular
gate counts its true inputs modulo m; no unrepresented advice. -/
namespace ATG.GuardedGateCompiler
open ATG.BoundedFormulaCircuit
noncomputable section

inductive MG where
  | const : Bool→MG
  | read : Nat→Nat→MG
  | neg : MG→MG
  | all : (k : Nat)→(Fin k→MG)→MG
  | any : (k : Nat)→(Fin k→MG)→MG
  | mod : (a k : Nat)→(Fin k→MG)→MG
  | table : (k : Nat)→((Fin k→Bool)→Bool)→(Fin k→MG)→MG

noncomputable def holds (m : Nat) (X : Nat→Nat→Prop) : MG→Prop
  | .const b => b=true
  | .read j i => X j i
  | .neg g => ¬holds m X g
  | .all _ f => ∀ i,holds m X (f i)
  | .any _ f => ∃ i,holds m X (f i)
  | .mod a k f => by classical exact (Finset.univ.filter (fun i : Fin k=>holds m X (f i))).card % m=a
  | .table _ g f => by classical exact g (fun i=>decide (holds m X (f i)))=true

def depthBound : Nat→MG→Prop
  | 0,.const _ | 0,.read _ _ => True
  | 0,_=>False
  | _+1,.const _ | _+1,.read _ _=>True
  | d+1,.neg g=>depthBound d g
  | d+1,.all _ f | d+1,.any _ f | d+1,.mod _ _ f | d+1,.table _ _ f=>∀ i,depthBound d (f i)

def fanBound (B : Nat) : MG→Prop
  | .const _ | .read _ _=>True
  | .neg g=>1≤B ∧ fanBound B g
  | .all k f | .any k f | .mod _ k f | .table k _ f=>k≤B ∧ ∀ i,fanBound B (f i)

def smallBound (H : Nat) : MG→Prop
  | .const _ | .read _ _=>True
  | .neg g=>smallBound H g
  | .all _ f | .any _ f | .mod _ _ f=>∀ i,smallBound H (f i)
  | .table k _ f=>k≤H ∧ ∀ i,smallBound H (f i)

theorem small_mono {H J : Nat} (h : H≤J) (g : MG) : smallBound H g→smallBound J g := by
  induction g with
  | const | read => intro _; trivial
  | neg g ih => exact ih
  | all k f ih | any k f ih | mod a k f ih => intro hf i; exact ih i (hf i)
  | table k g f ih => intro hf; exact ⟨hf.1.trans h,fun i=>ih i (hf.2 i)⟩

theorem depth_mono (d : Nat) (g : MG) : depthBound d g→depthBound (d+1) g := by
  induction d generalizing g with
  | zero => cases g <;> simp [depthBound]
  | succ d ih =>
    cases g with
    | const | read => simp [depthBound]
    | neg g => exact ih g
    | all k f | any k f | mod a k f | table k _ f => intro h i; exact ih (f i) (h i)

theorem depth_le {d e : Nat} (h : d≤e) (g : MG) : depthBound d g→depthBound e g := by
  induction e with
  | zero =>
    have : d=0 := by omega
    subst d
    exact id
  | succ e ih =>
    by_cases hd : d≤e
    · intro hg; exact depth_mono e g (ih hd hg)
    · have : d=e+1 := by omega
      subst d
      exact id

theorem fan_mono {A B : Nat} (h : A≤B) (g : MG) :
    fanBound A g→fanBound B g := by
  induction g with
  | const | read => intro _; trivial
  | neg g ih => intro hg; exact ⟨hg.1.trans h,ih hg.2⟩
  | all k f ih | any k f ih | mod a k f ih | table k _ f ih =>
    intro hg
    exact ⟨hg.1.trans h,fun i=>ih i (hg.2 i)⟩

def liftOrd (R : Nat→Nat→MG) : Gate→MG
  | .const b=>.const b
  | .read j i=>R j i
  | .neg g=>.neg (liftOrd R g)
  | .all k f=>.all k (fun i=>liftOrd R (f i))
  | .any k f=>.any k (fun i=>liftOrd R (f i))

theorem liftOrd_correct (m : Nat) (X : Nat→Nat→Prop) (R : Nat→Nat→MG) (g : Gate) :
    holds m X (liftOrd R g) ↔ ATG.BoundedFormulaCircuit.holds (fun j i=>holds m X (R j i)) g := by
  induction g with
  | const | read => rfl
  | neg g ih => exact not_congr ih
  | all k f ih => exact forall_congr' ih
  | any k f ih => exact exists_congr ih

theorem liftOrd_depth (R : Nat→Nat→MG) (D : Nat)
    (hR : ∀ j i,depthBound D (R j i)) : ∀ d g,
    boundedDepth d g→depthBound (D+d) (liftOrd R g) := by
  intro d
  induction d with
  | zero =>
    intro g hg
    cases g with
    | const b => cases D <;> trivial
    | read j i => exact hR j i
    | neg | all | any => exact False.elim hg
  | succ d ih =>
    intro g hg
    cases g with
    | const => trivial
    | read j i => exact depth_le (by omega : D≤D+d+1) _ (hR j i)
    | neg g => exact ih g hg
    | all k f | any k f => intro i; exact ih (f i) (hg i)

theorem liftOrd_fan (R : Nat→Nat→MG) (C : Nat)
    (hR : ∀ j i,fanBound C (R j i)) (g : Gate) :
    ATG.BoundedFormulaCircuit.fanBound C g → fanBound C (liftOrd R g) := by
  induction g with
  | const => intro _; trivial
  | read j i => intro _; exact hR j i
  | neg g ih => intro h; exact ⟨h.1,ih h.2⟩
  | all k f ih | any k f ih =>
    intro h
    exact ⟨h.1,fun i=>ih i (h.2 i)⟩

theorem liftOrd_small (R : Nat→Nat→MG) (H : Nat)
    (hR : ∀ j i,smallBound H (R j i)) (g : Gate) : smallBound H (liftOrd R g) := by
  induction g with
  | const => trivial
  | read j i => exact hR j i
  | neg g ih => exact ih
  | all k f ih | any k f ih => exact ih

def both (a b : MG) : MG := .all 2 fun i=>if i.val=0 then a else b

theorem both_holds (m : Nat) (X : Nat→Nat→Prop) (a b : MG) :
    holds m X (both a b)↔holds m X a∧holds m X b := by
  change (∀ i:Fin 2,holds m X (if i.val=0 then a else b))↔_
  constructor
  · intro h; exact ⟨by simpa using h ⟨0,by decide⟩,by simpa using h ⟨1,by decide⟩⟩
  · intro h i; split <;> first | exact h.1 | exact h.2

theorem both_depth {d : Nat} {a b : MG} (ha : depthBound d a) (hb : depthBound d b) :
    depthBound (d+1) (both a b) := by
  intro i
  change depthBound d (if i.val=0 then a else b)
  split <;> assumption

theorem both_fan {C : Nat} {a b : MG} (hC : 2≤C)
    (ha : fanBound C a) (hb : fanBound C b) : fanBound C (both a b) := by
  refine ⟨hC,fun i=>?_⟩
  change fanBound C (if i.val=0 then a else b)
  split <;> assumption

#print axioms small_mono
#print axioms liftOrd_small
#print axioms depth_mono
#print axioms depth_le
#print axioms fan_mono
#print axioms liftOrd_correct
#print axioms liftOrd_depth
#print axioms liftOrd_fan
#print axioms both_holds
#print axioms both_depth
#print axioms both_fan
end
end ATG.GuardedGateCompiler
