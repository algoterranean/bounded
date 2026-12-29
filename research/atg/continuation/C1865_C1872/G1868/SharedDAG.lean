import Std
set_option maxHeartbeats 2000000
namespace G1868

def coherent (a : Bool × Bool) : Prop := ¬ (a.1 = true ∧ a.2 = true)
def complete (a : Bool × Bool) : Prop := a.1 = !a.2
def sub (a b : Bool × Bool) : Prop :=
  (a.1 = true → b.1 = true) ∧ (a.2 = true → b.2 = true)
def available (a : Bool × Bool) : Bool := a.1 || a.2

inductive Op where
  | inv | and | or | totalAnd | totalOr | swap
  deriving DecidableEq

def evalOp (o : Op) (a b : Bool × Bool) : Bool × Bool :=
  match o with
  | .inv | .swap => (a.2,a.1)
  | .and => (a.1 && b.1,a.2 || b.2)
  | .or => (a.1 || b.1,a.2 && b.2)
  | .totalAnd => (a.1 && b.1 && available a && available b,a.2 || b.2)
  | .totalOr => ((a.1 || b.1) && available a && available b,a.2 && b.2)

theorem local_coherent (o : Op) (a b : Bool × Bool)
    (ha : coherent a) (hb : coherent b) : coherent (evalOp o a b) := by
  rcases a with ⟨ap,an⟩
  rcases b with ⟨bp,bn⟩
  cases o <;> cases ap <;> cases an <;> cases bp <;> cases bn <;>
    simp_all [evalOp,coherent,available]

theorem local_complete (o : Op) (a b : Bool × Bool)
    (ha : complete a) (hb : complete b) : complete (evalOp o a b) := by
  rcases a with ⟨ap,an⟩
  rcases b with ⟨bp,bn⟩
  cases o <;> cases ap <;> cases an <;> cases bp <;> cases bn <;>
    simp_all [evalOp,complete,available]

theorem local_mono (o : Op) (a b c d : Bool × Bool)
    (ha : sub a c) (hb : sub b d) : sub (evalOp o a b) (evalOp o c d) := by
  rcases a with ⟨ap,an⟩; rcases b with ⟨bp,bn⟩
  rcases c with ⟨cp,cn⟩; rcases d with ⟨dp,dn⟩
  cases o <;> cases ap <;> cases an <;> cases bp <;> cases bn <;>
    cases cp <;> cases cn <;> cases dp <;> cases dn <;>
    simp_all [evalOp,sub,available]

theorem sub_trans (a b c : Bool × Bool) (h : sub a b) (k : sub b c) : sub a c :=
  ⟨fun u => k.1 (h.1 u),fun u => k.2 (h.2 u)⟩

theorem sub_coherent (a b : Bool × Bool) (h : sub a b)
    (hc : coherent b) : coherent a := by
  intro u
  exact hc ⟨h.1 u.1,h.2 u.2⟩

/-- Every accepted active topological table lies below the maximal evaluation.
    The induction hypothesis supplies actual predecessor rows, not arbitrary values. -/
theorem table_below {n : Nat} (table maximal : Nat → Bool × Bool)
    (node : Nat → Option (Op × Nat × Nat))
    (base : ∀ i, i < n → node i = none → sub (table i) (maximal i))
    (step : ∀ i o a b, i < n → node i = some (o,a,b) →
      a < i ∧ b < i ∧ sub (table i) (evalOp o (table a) (table b)) ∧
      maximal i = evalOp o (maximal a) (maximal b)) :
    ∀ i, i < n → sub (table i) (maximal i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    cases hn : node i with
    | none => exact base i hi hn
    | some v =>
      rcases v with ⟨o,a,b⟩
      obtain ⟨ha,hb,ht,hm⟩ := step i o a b hi hn
      rw [hm]
      exact sub_trans _ _ _ ht (local_mono _ _ _ _ _ (ih a ha (Nat.lt_trans ha hi)) (ih b hb (Nat.lt_trans hb hi)))

theorem opposite_tables_impossible (u v m : Bool × Bool) (hu : sub u m)
    (hv : sub v m) (hm : coherent m) (p : u.1 = true) (q : v.2 = true) : False :=
  hm ⟨hu.1 p,hv.2 q⟩

#print axioms local_coherent
#print axioms local_complete
#print axioms local_mono
#print axioms table_below
#print axioms opposite_tables_impossible
end G1868
