import Lean
namespace NativeBoundAudit1139

-- Literal raw verifier: |F|=3n+1, cap≤n, |A|=cap+2.
-- Empty marked formula/assignment are both of length 1.
theorem assignment_bound (n cap raw assn : Nat) (hcap:cap≤n)
    (hraw : raw=3*n+1) (hassn:assn=cap+2) : assn≤raw+1 := by omega
theorem assignment_nonempty_bound (n cap raw assn : Nat) (hn:1≤n)
    (hcap:cap≤n) (hraw : raw=3*n+1) (hassn:assn=cap+2) :
    assn≤raw := by omega
theorem representative_exists (r : Nat) :
    ∃ x:Nat, x=2^r-1 := ⟨2^r-1,rfl⟩
theorem representative_magnitude (r : Nat) : 2^r-1<2^r := by
  have :=Nat.two_pow_pos r
  omega

-- Abstract KPT guard. With Y1=0 and Y2=1 the whole disjunction
-- is a tautology independently of Q. A true Q is the minimal
-- nonempty prefix. This is the precise CK Def.6.7 loophole.
def guard (Q : Prop) (Y : Bool) : Prop := Y=true ∨ Q

theorem two_round_guard (Q R : Prop) : guard Q false ∨ guard R true := by
  exact Or.inr (Or.inl rfl)

theorem first_prefix_iff (Q : Prop) : guard Q false ↔ Q := by simp [guard]

theorem guard_sat_soundness {F A : Type} (SAT : F → A → Prop)
    (g : F → A) (f : F)
    (h : ∀ a,SAT f a → SAT f (g f))
    (hneg : ¬SAT f (g f)) : ∀ a,¬SAT f a := by
  intro a ha;exact hneg (h a ha)

-- Fixed native trace rectangle: first terminal time is bounded by
-- represented word length, not by the magnitude of a variable exponent.
theorem time_from_rectangle (r t w L : Nat) (hw:1≤w)
    (h:L=r+(t+1)*w+1) : t≤L := by
  have hh:=Nat.mul_le_mul_left (t+1) hw
  simp at hh
  omega

-- Deterministic state/tape simulation, abstract scan table with arbitrary
-- code and finite number k of work tapes. On every step the only cell
-- overwritten on a tape is its old head, and a head moves at most one.
inductive Move | left | stay | right deriving DecidableEq

def move (m : Move) (p : Nat) : Nat :=
  match m with
  | .left => p-1
  | .stay => p
  | .right => p+1

theorem move_bound (m : Move) (p i : Nat) (h:p≤i) : move m p≤i+1 := by
  cases m <;> simp [move] <;> omega

structure Config (k : Nat) where
  state : Nat
  input : Nat
  head : Fin k → Nat
  tape : Fin k → Nat → Nat
structure Row (k : Nat) where
  dest : Nat
  inputMove : Move
  write : Fin k → Nat
  workMove : Fin k → Move

def work (c : Config k) : Fin k → Nat := fun j=>c.tape j (c.head j)

def applyRow (c : Config k) (r : Row k) : Config k :=
  ⟨r.dest,move r.inputMove c.input,
   fun j=>move (r.workMove j) (c.head j),
   fun j p=>if p=c.head j then r.write j else c.tape j p⟩

def step (table : Nat → Nat → (Fin k → Nat) → Row k)
    (inputAt : Nat → Nat) (c : Config k) : Config k :=
  applyRow c (table c.state (inputAt c.input) (work c))

def Agree (B : Nat) (c d : Config k) : Prop :=
  c.state=d.state ∧ c.input=d.input ∧ c.head=d.head ∧
  ∀ j p,p≤B → c.tape j p=d.tape j p

theorem same_scan {c d : Config k} {B:Nat}
    (h:Agree B c d) (hh:∀ j,c.head j≤B) : work c = work d := by
  funext j
  unfold work
  rw [←h.2.2.1]
  exact h.2.2.2 j (c.head j) (hh j)

theorem same_row {c d : Config k} {B:Nat}
    (table : Nat → Nat → (Fin k → Nat) → Row k) (inputAt:Nat→Nat)
    (h:Agree B c d) (hh:∀ j,c.head j≤B) :
    table c.state (inputAt c.input) (work c)=
      table d.state (inputAt d.input) (work d) := by
  rw [h.1,h.2.1,same_scan h hh]

theorem row_preserves_agreement {c d : Config k} {B:Nat}
    (h:Agree B c d) (r:Row k) :
    Agree B (applyRow c r) (applyRow d r) := by
  refine ⟨rfl,?_,?_,?_⟩
  · change move r.inputMove c.input=move r.inputMove d.input
    rw [h.2.1]
  · funext j
    change move (r.workMove j) (c.head j)=move (r.workMove j) (d.head j)
    rw [h.2.2.1]
  · intro j p hp
    change (if p=c.head j then r.write j else c.tape j p)=
           (if p=d.head j then r.write j else d.tape j p)
    rw [←h.2.2.1]
    by_cases he:p=c.head j
    · simp [he]
    · simp [he,h.2.2.2 j p hp]

theorem step_preserves_agreement {c d : Config k} {B:Nat}
    (table : Nat → Nat → (Fin k → Nat) → Row k) (inputAt:Nat→Nat)
    (h:Agree B c d) (hh:∀ j,c.head j≤B) :
    Agree B (step table inputAt c) (step table inputAt d) := by
  unfold step
  rw [←same_row table inputAt h hh]
  exact row_preserves_agreement h _

theorem step_head_bound (table : Nat → Nat → (Fin k → Nat) → Row k)
    (inputAt:Nat→Nat) (c:Config k) (i:Nat)
    (h:∀j,c.head j≤i) : ∀ j,(step table inputAt c).head j≤i+1 := by
  intro j
  exact move_bound _ _ _ (h j)

def run (table : Nat → Nat → (Fin k → Nat) → Row k)
    (inputAt:Nat→Nat) (c:Config k) : Nat→Config k
  | 0=>c
  | i+1=>step table inputAt (run table inputAt c i)

theorem run_head_bound (table : Nat → Nat → (Fin k → Nat) → Row k)
    (inputAt:Nat→Nat) (c:Config k) (h:∀j,c.head j=0) (i:Nat) :
    ∀j,(run table inputAt c i).head j≤i := by
  induction i with
  | zero=>intro j;change c.head j≤0;rw [h j]; exact Nat.le_refl _
  | succ i ih=>exact step_head_bound table inputAt _ i ih

theorem run_prefix_agreement {c d : Config k} {B:Nat}
    (table : Nat → Nat → (Fin k → Nat) → Row k) (inputAt:Nat→Nat)
    (h0:Agree B c d) (hh:∀j,c.head j=0)
    (i:Nat) (hi:i≤B) :
    Agree B (run table inputAt c i) (run table inputAt d i) := by
  induction i with
  | zero=>exact h0
  | succ i ih=>
    apply step_preserves_agreement table inputAt (ih (by omega))
    intro j
    exact Nat.le_trans (run_head_bound table inputAt c hh i j) (by omega)

theorem terminal_verdict_same {c d : Config k} {B:Nat}
    (table : Nat → Nat → (Fin k → Nat) → Row k) (inputAt:Nat→Nat)
    (h0:Agree B c d) (hh:∀j,c.head j=0) (i:Nat) (hi:i≤B) :
    (run table inputAt c i).state=(run table inputAt d i).state :=
  (run_prefix_agreement table inputAt h0 hh i hi).1

#print axioms assignment_bound
#print axioms assignment_nonempty_bound
#print axioms representative_exists
#print axioms representative_magnitude
#print axioms two_round_guard
#print axioms first_prefix_iff
#print axioms guard_sat_soundness
#print axioms time_from_rectangle
#print axioms move_bound
#print axioms same_scan
#print axioms same_row
#print axioms row_preserves_agreement
#print axioms step_preserves_agreement
#print axioms step_head_bound
#print axioms run_head_bound
#print axioms run_prefix_agreement
#print axioms terminal_verdict_same
end NativeBoundAudit1139
