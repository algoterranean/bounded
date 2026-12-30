import Std
namespace L2397

def gate (p q x : Bool) : Bool :=
  ((!p || if x then !q else q) && (p || if x then q else !q))

theorem gate_exact (p q x : Bool) :
    gate p q x = true ↔ q = Bool.xor p x := by
  cases p <;> cases q <;> cases x <;> decide

def runParity (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => Bool.xor (runParity x n) (x n)

theorem unique_prefix (x y : Nat → Bool) (n : Nat)
    (h0 : y 0=false) (h : ∀ i<n,gate (y i) (y (i+1)) (x i)=true) :
    ∀ i≤n,y i=runParity x i := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    have he := (gate_exact (y i) (y (i+1)) (x i)).mp (h i (by omega))
    rw [he,ih (by omega)]
    rfl

theorem complement_prefix (x r : Nat → Bool) (n : Nat)
    (h0 : r 0=true) (h : ∀ i<n,r (i+1)=Bool.xor (r i) (x i)) :
    ∀ i≤n,(!(r i))=runParity x i := by
  intro i
  induction i with
  | zero => intro _; simp [runParity,h0]
  | succ i ih =>
    intro hi
    have hh := h i (by omega)
    have he:=ih (by omega)
    rw [hh,runParity,← he]
    cases r i <;> cases x i <;> rfl

theorem physical_offset (i : Nat) :
    2*(15*(i+2)-1)+1 < 2*(15*(i+2)) := by omega

theorem no_leak {F R W : Type} (Val : F→W→Prop) (Record : F→R→Prop)
    (f g : F) (project : R→W) (r : R)
    (h : ∀ z,Record g z→Val f (project z)) (hg : Record g r) :
    ∃ w,Val f w := ⟨project r,h r hg⟩

theorem no_preservation {F R W : Type} (Val : F→W→Prop) (Record : F→R→Prop)
    (Q : F→W→R→Prop) (f g : F) (project : R→W) (r z : R)
    (h : ∀ z,Record g z→Val f (project z)) (hg : Record g r)
    (no : ∀ w,Val f w→¬Q f w z) : ¬ Q f (project r) z :=
  no _ (h r hg)

#print axioms gate_exact
#print axioms unique_prefix
#print axioms complement_prefix
#print axioms physical_offset
#print axioms no_leak
#print axioms no_preservation
end L2397
