import Std
namespace Trace2559

inductive Op
  | zero | neg | conj | disj
  deriving DecidableEq, Repr
def gate : Op → Bool → Bool → Bool
  | .zero, _, _ => false
  | .neg, x, _ => !x
  | .conj, x, y => x && y
  | .disj, x, y => x || y

/-- Two local rows agreeing on all input wires and respecting the same
earlier-wire gate equations agree on every active wire. -/
theorem row_unique (n s : Nat) (op : Nat→Op) (a b : Nat→Nat) (u v : Nat→Bool)
    (earlier : ∀ g, g<s → a g<n+g ∧ b g<n+g)
    (base : ∀ i, i<n → u i=v i)
    (hu : ∀ g, g<s → u (n+g)=gate (op g) (u (a g)) (u (b g)))
    (hv : ∀ g, g<s → v (n+g)=gate (op g) (v (a g)) (v (b g))) :
    ∀ i, i<n+s → u i=v i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h : i<n
    · exact base _ h
    · let g:=i-n
      have he : n+g=i := by dsimp [g]; omega
      have hg : g<s := by dsimp [g]; omega
      obtain ⟨ha,hb⟩:=earlier g hg
      have ha' : a g<i := by omega
      have hb' : b g<i := by omega
      have ea:=ih (a g) ha' (by omega)
      have eb:=ih (b g) hb' (by omega)
      rw [←he,hu g hg,hv g hg,ea,eb]

/-- A trace accepted by the actual local equations must return the same
output bit as a genuine evaluation row. -/
theorem trace_output_exact (n s out : Nat)
    (op : Nat→Op) (a b : Nat→Nat) (trace actual : Nat→Bool)
    (earlier : ∀ g, g<s → a g<n+g ∧ b g<n+g)
    (base : ∀ i, i<n → trace i=actual i)
    (ht : ∀ g, g<s → trace (n+g)=gate (op g) (trace (a g)) (trace (b g)))
    (ha : ∀ g, g<s → actual (n+g)=gate (op g) (actual (a g)) (actual (b g)))
    (ho : out<n+s) :
    trace out=actual out :=
  row_unique n s op a b trace actual earlier base ht ha out ho

/-- A Teacher reply with genuine input table and local trace gives a
literal match, rather than assuming that arbitrary truth-table equality
could be evaluated by a V0 string function. -/
theorem teacher_match {C X V Y J : Type} (legal : C→Prop)
    (inputs : X→Prop) (check : C→X→V→Prop)
    (out : C→V→J→Bool) (bit : Y→J→Bool)
    (c : C) (x : X) (v : V) (y : Y)
    (hl : legal c) (hi : inputs x) (hv : check c x v)
    (hy : ∀ j, out c v j=bit y j) :
    ∃ c x v, legal c ∧ inputs x ∧ check c x v ∧ ∀ j, out c v j=bit y j :=
  ⟨c,x,v,hl,hi,hv,hy⟩

/-- Bounded row induction suffices for uniqueness of a deterministic
input enumeration; actual bitwise carry is the fixed next operation. -/
theorem input_chain_unique {Row : Type} (M : Nat) (next : Row→Row)
    (x y : Nat→Row) (h0 : x 0=y 0)
    (hx : ∀ j, j+1<M → x (j+1)=next (x j))
    (hy : ∀ j, j+1<M → y (j+1)=next (y j)) :
    ∀ j, j<M → x j=y j := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    rw [hx j (by omega),hy j (by omega),ih (by omega)]

/-- If a stronger statement supplies an actual mismatching trace for each
legal circuit, local trace uniqueness implies the weaker all-traces
nonmatch assertion. No total trace-existence axiom is used. -/
theorem strong_implies_weak {C X V Y J : Type} (legal : C→Prop)
    (inputs : X→Prop) (check : C→X→V→Prop)
    (out : C→V→J→Bool) (bit : Y→J→Bool)
    (uniq : ∀ c x v x' v', legal c → inputs x → inputs x' →
      check c x v → check c x' v' → ∀ j, out c v j=out c v' j)
    (y : Y)
    (strong : ∀ c, legal c → ∃ x v j, inputs x ∧ check c x v ∧ out c v j≠bit y j) :
    ∀ c x v, legal c → inputs x → check c x v → ¬ (∀ j, out c v j=bit y j) := by
  intro c x v hc hx hv hmatch
  obtain ⟨x',v',j,hx',hv',hm⟩:=strong c hc
  exact hm ((uniq c x' v' x v hc hx' hx hv' hv j).trans (hmatch j))

#print axioms row_unique
#print axioms trace_output_exact
#print axioms teacher_match
#print axioms input_chain_unique
#print axioms strong_implies_weak
end Trace2559
