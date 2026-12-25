import MixedGateCompiler

/-! Uniform realizers: every gate is a function of syntactic query and
ordinary input SCALE only, never of the realized input X. -/
namespace ATG.MixedGateCompiler
open ATG.CoordinateResourcePrograms ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.BoundedFormulaCircuit ATG.TwoSorted
noncomputable section

def inputBits (X : List Bool) (j i : Nat) : Prop := j=0 ∧ rawBit i X

structure Family (m : Nat) {A : Type} (P : Nat→List Bool→A→Prop) where
  gate : Nat→A→MG
  D : Nat
  fan : Nat→Nat
  growth : Growth fan
  depth_ok : ∀ n a,depthBound D (gate n a)
  fan_ok : ∀ n a,fanBound (fan n) (gate n a)
  correct : ∀ n X, X.length≤n+2→∀ a,holds m (inputBits X) (gate n a)↔P n X a

variable {m : Nat} {A B : Type}

def Family.congr {P Q : Nat→List Bool→A→Prop} (F : Family m P)
    (h : ∀ n X, X.length≤n+2→∀ a,P n X a↔Q n X a) : Family m Q :=
  ⟨F.gate,F.D,F.fan,F.growth,F.depth_ok,F.fan_ok,
    fun n X hx a=>(F.correct n X hx a).trans (h n X hx a)⟩

def Family.reindex {P : Nat→List Bool→A→Prop} (F : Family m P)
    (f : Nat→B→A) : Family m (fun n X b=>P n X (f n b)) :=
  ⟨fun n a=>F.gate n (f n a),F.D,F.fan,F.growth,
    fun n a=>F.depth_ok n _,fun n a=>F.fan_ok n _,fun n X hx a=>F.correct n X hx _⟩

def Family.static (P : Nat→A→Prop) : Family m (fun n _ a=>P n a) := by
  classical
  exact ⟨fun n a=>.const (decide (P n a)),0,fun _=>1,growth_const 1,
    fun _ _=>trivial,fun _ _=>trivial,fun n X hx a=>by simp [holds]⟩

def Family.both {P Q : Nat→List Bool→A→Prop} (F : Family m P) (G : Family m Q) :
    Family m (fun n X a=>P n X a∧Q n X a) where
  gate n a := ATG.MixedGateCompiler.both (F.gate n a) (G.gate n a)
  D := max F.D G.D+1
  fan n := F.fan n+G.fan n+2
  growth := growth_add (growth_add F.growth G.growth) (growth_const 2)
  depth_ok n a := both_depth (depth_le (Nat.le_max_left ..) _ (F.depth_ok n a))
    (depth_le (Nat.le_max_right ..) _ (G.depth_ok n a))
  fan_ok n a := both_fan (C:=F.fan n+G.fan n+2) (by omega) (fan_mono (by omega) _ (F.fan_ok n a))
    (fan_mono (by omega) _ (G.fan_ok n a))
  correct n X hx a := (both_holds _ _ _ _).trans (and_congr (F.correct n X hx a) (G.correct n X hx a))

def Family.any {P : Nat→List Bool→(A×Nat)→Prop} (F : Family m P)
    (Bnd : Nat→Nat) (hB : Growth Bnd) :
    Family m (fun n X a=>∃ i<Bnd n,P n X (a,i)) where
  gate n a := .any (Bnd n) (fun i=>F.gate n (a,i.val))
  D := F.D+1
  fan n := Bnd n+F.fan n
  growth := growth_add hB F.growth
  depth_ok n a := fun i=>F.depth_ok n (a,i.val)
  fan_ok n a := ⟨by omega,fun i=>fan_mono (by omega) _ (F.fan_ok n (a,i.val))⟩
  correct n X hx a := by
    change (∃ i:Fin (Bnd n),holds m (inputBits X) (F.gate n (a,i.val)))↔_
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i.val,i.isLt,(F.correct n X hx _).mp hi⟩
    · rintro ⟨i,hi,hp⟩; exact ⟨⟨i,hi⟩,(F.correct n X hx _).mpr hp⟩

def Family.choose {P Q : Nat→List Bool→A→Prop} (cond : Nat→A→Bool)
    (F : Family m P) (G : Family m Q) :
    Family m (fun n X a=>if cond n a then P n X a else Q n X a) := by
  classical
  exact {
    gate n a := if cond n a then F.gate n a else G.gate n a
    D := max F.D G.D
    fan n := F.fan n+G.fan n
    growth := growth_add F.growth G.growth
    depth_ok := fun n a=>by split <;> first | exact depth_le (Nat.le_max_left ..) _ (F.depth_ok n a) | exact depth_le (Nat.le_max_right ..) _ (G.depth_ok n a)
    fan_ok := fun n a=>by split <;> first | exact fan_mono (by omega) _ (F.fan_ok n a) | exact fan_mono (by omega) _ (G.fan_ok n a)
    correct := fun n X hx a=>by split <;> first | exact F.correct n X hx a | exact G.correct n X hx a
  }

/-- Local ordinary gates are compiled from the charged scale and query only,
then all reads are replaced by actual prior mixed gate families. -/
def Family.compose {P : Nat→List Bool→(Nat×Nat)→Prop}
    {Q : Nat→List Bool→A→Prop} (F : Family m P) (g : Nat→A→Gate)
    (d : Nat) (C : Nat→Nat) (hC : Growth C)
    (hd : ∀ n a,boundedDepth d (g n a)) (hf : ∀ n a,ATG.BoundedFormulaCircuit.fanBound (C n) (g n a))
    (hc : ∀ n X,X.length≤n+2→∀ a,
      ATG.BoundedFormulaCircuit.holds (fun j i=>P n X (j,i)) (g n a)↔Q n X a) :
    Family m Q where
  gate n a := liftOrd (fun j i=>F.gate n (j,i)) (g n a)
  D := F.D+d
  fan n := F.fan n+C n
  growth := growth_add F.growth hC
  depth_ok n a := liftOrd_depth _ _ (fun j i=>F.depth_ok n _) _ _ (hd n a)
  fan_ok n a := liftOrd_fan _ _ (fun j i=>fan_mono (by omega) _ (F.fan_ok n _)) _
    (ATG.BoundedFormulaCircuit.fan_mono (by omega) _ (hf n a))
  correct n X hx a := by
    rw [liftOrd_correct,ATG.BoundedCircuitComposition.holds_congr _ _ (fun j i=>F.correct n X hx (j,i))]
    exact hc n X hx a

def Family.input (m : Nat) : Family m (fun _ X i=>rawBit i X) :=
  ⟨fun _ i=>.read 0 i,0,fun _=>1,growth_const 1,fun _ _=>trivial,fun _ _=>trivial,
    fun n X hx i=>by simp [holds,inputBits]⟩

end
end ATG.MixedGateCompiler
