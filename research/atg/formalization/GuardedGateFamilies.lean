import GuardedGateCompiler

/-! Uniform realizers: every gate is a function of syntactic query and
ordinary input SCALE only, never of the realized input X. -/
namespace ATG.GuardedGateCompiler
open ATG.CoordinateResourcePrograms ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.BoundedFormulaCircuit ATG.TwoSorted
noncomputable section

def inputBits (X : List Bool) (j i : Nat) : Prop := j=0 ∧ rawBit i X

structure Family (m : Nat) (H : Nat→Nat) {A : Type} (P : Nat→List Bool→A→Prop) where
  gate : Nat→A→MG
  D : Nat
  fan : Nat→Nat
  growth : Growth fan
  depth_ok : ∀ n a,depthBound D (gate n a)
  fan_ok : ∀ n a,fanBound (fan n) (gate n a)
  small_ok : ∀ n a,smallBound (H n) (gate n a)
  correct : ∀ n X, X.length≤n+2→∀ a,holds m (inputBits X) (gate n a)↔P n X a

variable {m : Nat} {H : Nat→Nat} {A B : Type}

def Family.congr {P Q : Nat→List Bool→A→Prop} (F : Family m H P)
    (h : ∀ n X, X.length≤n+2→∀ a,P n X a↔Q n X a) : Family m H Q :=
  ⟨F.gate,F.D,F.fan,F.growth,F.depth_ok,F.fan_ok,F.small_ok,
    fun n X hx a=>(F.correct n X hx a).trans (h n X hx a)⟩

def Family.reindex {P : Nat→List Bool→A→Prop} (F : Family m H P)
    (f : Nat→B→A) : Family m H (fun n X b=>P n X (f n b)) :=
  ⟨fun n a=>F.gate n (f n a),F.D,F.fan,F.growth,
    fun n a=>F.depth_ok n (f n a),fun n a=>F.fan_ok n (f n a),fun n a=>F.small_ok n (f n a),fun n X hx a=>F.correct n X hx (f n a)⟩

def Family.static (P : Nat→A→Prop) : Family m H (fun n _ a=>P n a) := by
  classical
  exact ⟨fun n a=>.const (decide (P n a)),0,fun _=>1,growth_const 1,
    fun _ _=>trivial,fun _ _=>trivial,fun _ _=>trivial,fun n X hx a=>by simp [holds]⟩

def Family.both {P Q : Nat→List Bool→A→Prop} (F : Family m H P) (G : Family m H Q) :
    Family m H (fun n X a=>P n X a∧Q n X a) where
  gate n a := ATG.GuardedGateCompiler.both (F.gate n a) (G.gate n a)
  D := max F.D G.D+1
  fan n := F.fan n+G.fan n+2
  growth := growth_add (growth_add F.growth G.growth) (growth_const 2)
  depth_ok n a := both_depth (depth_le (Nat.le_max_left ..) _ (F.depth_ok n a))
    (depth_le (Nat.le_max_right ..) _ (G.depth_ok n a))
  fan_ok n a := both_fan (C:=F.fan n+G.fan n+2) (by omega) (fan_mono (by omega) _ (F.fan_ok n a))
    (fan_mono (by omega) _ (G.fan_ok n a))
  small_ok n a := by intro i; change smallBound (H n) (if i.val=0 then F.gate n a else G.gate n a); split <;> first | exact F.small_ok n a | exact G.small_ok n a
  correct n X hx a := (both_holds _ _ _ _).trans (and_congr (F.correct n X hx a) (G.correct n X hx a))

def Family.any {P : Nat→List Bool→(A×Nat)→Prop} (F : Family m H P)
    (Bnd : Nat→Nat) (hB : Growth Bnd) :
    Family m H (fun n X a=>∃ i<Bnd n,P n X (a,i)) where
  gate n a := .any (Bnd n) (fun i=>F.gate n (a,i.val))
  D := F.D+1
  fan n := Bnd n+F.fan n
  growth := growth_add hB F.growth
  depth_ok n a := fun i=>F.depth_ok n (a,i.val)
  fan_ok n a := ⟨by omega,fun i=>fan_mono (by omega) _ (F.fan_ok n (a,i.val))⟩
  small_ok n a := fun i=>F.small_ok n (a,i.val)
  correct n X hx a := by
    change (∃ i:Fin (Bnd n),holds m (inputBits X) (F.gate n (a,i.val)))↔_
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i.val,i.isLt,(F.correct n X hx _).mp hi⟩
    · rintro ⟨i,hi,hp⟩; exact ⟨⟨i,hi⟩,(F.correct n X hx _).mpr hp⟩

def Family.choose {P Q : Nat→List Bool→A→Prop} (cond : Nat→A→Bool)
    (F : Family m H P) (G : Family m H Q) :
    Family m H (fun n X a=>if cond n a then P n X a else Q n X a) := by
  classical
  exact {
    gate n a := if cond n a then F.gate n a else G.gate n a
    D := max F.D G.D
    fan n := F.fan n+G.fan n
    growth := growth_add F.growth G.growth
    depth_ok := fun n a=>by split <;> first | exact depth_le (Nat.le_max_left ..) _ (F.depth_ok n a) | exact depth_le (Nat.le_max_right ..) _ (G.depth_ok n a)
    fan_ok := fun n a=>by split <;> first | exact fan_mono (by omega) _ (F.fan_ok n a) | exact fan_mono (by omega) _ (G.fan_ok n a)
    small_ok := fun n a=>by split <;> first | exact F.small_ok n a | exact G.small_ok n a
    correct := fun n X hx a=>by split <;> first | exact F.correct n X hx a | exact G.correct n X hx a
  }

/-- Local ordinary gates are compiled from the charged scale and query only,
then all reads are replaced by actual prior mixed gate families. -/
def Family.compose {P : Nat→List Bool→(Nat×Nat)→Prop}
    {Q : Nat→List Bool→A→Prop} (F : Family m H P) (g : Nat→A→Gate)
    (d : Nat) (C : Nat→Nat) (hC : Growth C)
    (hd : ∀ n a,boundedDepth d (g n a)) (hf : ∀ n a,ATG.BoundedFormulaCircuit.fanBound (C n) (g n a))
    (hc : ∀ n X,X.length≤n+2→∀ a,
      ATG.BoundedFormulaCircuit.holds (fun j i=>P n X (j,i)) (g n a)↔Q n X a) :
    Family m H Q where
  gate n a := liftOrd (fun j i=>F.gate n (j,i)) (g n a)
  D := F.D+d
  fan n := F.fan n+C n
  growth := growth_add F.growth hC
  depth_ok n a := liftOrd_depth _ _ (fun j i=>F.depth_ok n _) _ _ (hd n a)
  fan_ok n a := liftOrd_fan _ _ (fun j i=>fan_mono (by omega) _ (F.fan_ok n _)) _
    (ATG.BoundedFormulaCircuit.fan_mono (by omega) _ (hf n a))
  small_ok n a := liftOrd_small _ _ (fun j i=>F.small_ok n _) _
  correct n X hx a := by
    rw [liftOrd_correct,ATG.BoundedCircuitComposition.holds_congr _ _ (fun j i=>F.correct n X hx (j,i))]
    exact hc n X hx a

def Family.input (m : Nat) (H : Nat→Nat) : Family m H (fun _ X i=>rawBit i X) :=
  ⟨fun _ i=>.read 0 i,0,fun _=>1,growth_const 1,fun _ _=>trivial,fun _ _=>trivial,fun _ _=>trivial,
    fun n X hx i=>by simp [holds,inputBits]⟩

def tableProp {k : Nat} (f : (Fin k→Bool)→Bool) (P : Fin k→Prop) : Prop := by
  classical exact f (fun i=>decide (P i))=true

def Family.table {P : Nat→List Bool→(A×Nat)→Prop} (F : Family m H P)
    (Bnd : Nat→A→Nat) (C : Nat→Nat) (hC : Growth C)
    (hB : ∀ n a,Bnd n a≤C n) (hH : ∀ n a,Bnd n a≤H n)
    (f : (n : Nat)→(a : A)→((Fin (Bnd n a)→Bool)→Bool)) :
    Family m H (fun n X a=>tableProp (f n a) (fun i=>P n X (a,i.val))) where
  gate n a := .table (Bnd n a) (f n a) (fun i=>F.gate n (a,i.val))
  D := F.D+1
  fan n := C n+F.fan n
  growth := growth_add hC F.growth
  depth_ok n a := fun i=>F.depth_ok n _
  fan_ok n a := ⟨(hB n a).trans (by omega),fun i=>fan_mono (by omega) _ (F.fan_ok n _)⟩
  small_ok n a := ⟨hH n a,fun i=>F.small_ok n _⟩
  correct n X hx a := by
    classical
    unfold tableProp
    change (f n a (fun i=>decide (holds m (inputBits X) (F.gate n (a,i.val))))=true)↔_
    simp only [F.correct n X hx]

#print axioms Family.table

end
end ATG.GuardedGateCompiler
