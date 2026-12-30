import Std
namespace G3084

inductive Gate where
  | input
  | const (b : Bool)
  | xor (a b : Nat)
  | and (a b : Nat)
  | not (a : Nat)

def Gate.parents : Gate → List Nat
  | .input | .const _ => []
  | .xor a b | .and a b => [a,b]
  | .not a => [a]

def Gate.val (v : Nat→Bool) (i : Nat) : Gate→Bool
  | .input => v i
  | .const b => b
  | .xor a b => Bool.xor (v a) (v b)
  | .and a b => v a && v b
  | .not a => !(v a)

theorem gate_congr (g : Gate) (i : Nat) (u v : Nat→Bool)
    (hi : g = .input → u i=v i)
    (hp : ∀ j∈g.parents,u j=v j) :
    g.val u i=g.val v i := by
  cases g with
  | input => exact hi rfl
  | const b => rfl
  | xor a b =>
    have ha:=hp a (by simp [Gate.parents]);have hb:=hp b (by simp [Gate.parents])
    simp [Gate.val,ha,hb]
  | and a b =>
    have ha:=hp a (by simp [Gate.parents]);have hb:=hp b (by simp [Gate.parents])
    simp [Gate.val,ha,hb]
  | not a =>
    have ha:=hp a (by simp [Gate.parents]);simp [Gate.val,ha]

/-- Exact structural taint invariant. Safe nodes are frozen input,
    separator cut, or use only safe parents. Actual gate values agree. -/
theorem preserve_cut (g : Nat→Gate) (u v : Nat→Bool) (safe cut : Nat→Prop)
    (topo : ∀ i j, j∈(g i).parents → j<i)
    (actualU : ∀ i,u i=(g i).val u i)
    (actualV : ∀ i,v i=(g i).val v i)
    (cutEq : ∀ i,cut i→u i=v i)
    (fixedInput : ∀ i,safe i→¬cut i→g i=.input→u i=v i)
    (safeParent : ∀ i,safe i→¬cut i→∀ j∈(g i).parents,safe j) :
    ∀ i,safe i→u i=v i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hs
    by_cases hc:cut i
    · exact cutEq i hc
    · calc
        u i = (g i).val u i := actualU i
        _ = (g i).val v i := gate_congr (g i) i u v
          (fun h=>fixedInput i hs hc h)
          (fun j hj=>ih j (topo i j hj) (safeParent i hs hc j hj))
        _ = v i := (actualV i).symm

theorem constant_factor (a b : Bool) :
    (a && b) = (if a then b else false) := by cases a <;> rfl

/-- Exact all-domain affine relation: preserving two basis signals
    preserves any literal third signal given by their XOR. -/
theorem xor_cut_redundancy (u v : Nat→Bool) (a b c : Nat)
    (hu : u c=Bool.xor (u a) (u b))
    (hv : v c=Bool.xor (v a) (v b))
    (ha:u a=v a) (hb:u b=v b) : u c=v c := by
  rw [hu,hv,ha,hb]

#print axioms gate_congr
#print axioms preserve_cut
#print axioms constant_factor
#print axioms xor_cut_redundancy
end G3084
