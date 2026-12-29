import Std
namespace Z2139

def set (a : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool :=
  fun j => if j=i then b else a j

theorem set_self (a : Nat → Bool) (i : Nat) (b : Bool) :
    set a i b i=b := by simp [set]
theorem set_other (a : Nat → Bool) (i j : Nat) (b : Bool) (h : j≠i) :
    set a i b j=a j := by simp [set,h]

def xorGate (a b c : Bool) : Prop :=
  (a || b || !c)=true ∧ (a || !b || c)=true ∧
  (!a || b || c)=true ∧ (!a || !b || !c)=true

def andGate (a b c : Bool) : Prop :=
  (!a || !b || c)=true ∧ (a || !c)=true ∧ (b || !c)=true

theorem xor_gate_exact (a b c : Bool) :
    xorGate a b c ↔ c=Bool.xor a b := by
  unfold xorGate; cases a <;> cases b <;> cases c <;> decide
theorem and_gate_exact (a b c : Bool) :
    andGate a b c ↔ c=(a && b) := by
  unfold andGate; cases a <;> cases b <;> cases c <;> decide

inductive G where
| zero | one | and (a b : Nat) | xor (a b : Nat)

def G.live : G → Nat → Prop
| .zero, _ => True
| .one, _ => True
| .and a b, i => a<i ∧ b<i
| .xor a b, i => a<i ∧ b<i

def G.val (a : Nat → Bool) : G → Bool
| .zero => false
| .one => true
| .and i j => a i && a j
| .xor i j => Bool.xor (a i) (a j)

def G.clauses (a : Nat → Bool) (i : Nat) : G → Prop
| .zero => a i=false
| .one => a i=true
| .and j k => andGate (a j) (a k) (a i)
| .xor j k => xorGate (a j) (a k) (a i)

theorem gate_eq (a : Nat → Bool) (i : Nat) (g : G) :
    g.clauses a i ↔ a i=g.val a := by
  cases g <;> simp [G.clauses,G.val,and_gate_exact,xor_gate_exact]

theorem gate_val_low_eq (a b : Nat → Bool) (i : Nat) (g : G)
    (h : g.live i) (eq : ∀ j<i, a j=b j) :
    g.val a=g.val b := by
  cases g with
  | zero => rfl
  | one => rfl
  | and j k => simp [G.val,eq j h.1,eq k h.2]
  | xor j k => simp [G.val,eq j h.1,eq k h.2]

theorem extend_one (a : Nat → Bool) (i : Nat) (g : G) (h : g.live i) :
    g.clauses (set a i (g.val a)) i := by
  apply (gate_eq _ _ _).2
  rw [set_self]
  apply gate_val_low_eq
  · exact h
  · intro j hj
    exact (set_other a i j (g.val a) (Nat.ne_of_lt hj)).symm

def extend (a : Nat → Bool) (i : Nat) (gs : List G) : Nat → Bool :=
  match gs with
  | [] => a
  | g::tail => extend (set a i (g.val a)) (i+1) tail

def legal (i : Nat) : List G → Prop
| [] => True
| g::tail => g.live i ∧ legal (i+1) tail

def allGates (a : Nat → Bool) (i : Nat) : List G → Prop
| [] => True
| g::tail => g.clauses a i ∧ allGates a (i+1) tail

theorem extend_prefix (a : Nat → Bool) (i : Nat) (gs : List G) :
    ∀ j<i, extend a i gs j=a j := by
  induction gs generalizing a i with
  | nil => intro j h; rfl
  | cons g gs ih =>
    intro j h
    simp only [extend]
    rw [ih _ _ j (Nat.lt_succ_of_lt h)]
    exact set_other a i j _ (Nat.ne_of_lt h)

theorem gate_preservation (a b : Nat → Bool) (i : Nat) (g : G)
    (h : g.live i) (eq : ∀ j≤i, a j=b j) :
    g.clauses a i ↔ g.clauses b i := by
  rw [gate_eq,gate_eq,eq i (Nat.le_refl _),
      gate_val_low_eq a b i g h (fun j h=>eq j (Nat.le_of_lt h))]

theorem extend_gates (a : Nat → Bool) (i : Nat) (gs : List G) :
    legal i gs → allGates (extend a i gs) i gs := by
  induction gs generalizing a i with
  | nil => intro h; trivial
  | cons g gs ih =>
    intro h
    have hg : g.live i := h.1
    have ht : legal (i+1) gs := h.2
    simp only [extend,allGates]
    constructor
    · apply (gate_preservation _ _ i g hg _).2 (extend_one a i g hg)
      intro j hj
      exact extend_prefix _ _ _ j (Nat.lt_succ_of_le hj)
    · exact ih _ _ ht

def prefixLocal (i : Nat) (p : (Nat→Bool)→Prop) : Prop :=
  ∀ a b, (∀ j<i, a j=b j) → (p a ↔ p b)

theorem fresh_extension_sat_iff (i : Nat) (gs : List G)
    (p : (Nat→Bool)→Prop) (hp : prefixLocal i p) (h : legal i gs) :
    (∃ a,p a) ↔ ∃ a,p a ∧ allGates a i gs := by
  constructor
  · intro ⟨a,ha⟩
    refine ⟨extend a i gs,?_,extend_gates a i gs h⟩
    exact (hp _ _ (extend_prefix a i gs)).2 ha
  · intro ⟨a,ha,_⟩
    exact ⟨a,ha⟩

#print axioms set_self
#print axioms set_other
#print axioms xor_gate_exact
#print axioms and_gate_exact
#print axioms gate_eq
#print axioms gate_val_low_eq
#print axioms extend_one
#print axioms extend_prefix
#print axioms gate_preservation
#print axioms extend_gates
#print axioms fresh_extension_sat_iff
end Z2139
