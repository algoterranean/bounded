import Lean
namespace ATG.ParityTrace2566

/-- Literal clause forbidding a specific Boolean triple. -/
def forbid (a b c u v w : Bool) : Bool :=
    (a != u) || (b != v) || (c != w)

/-- Four disallowed assignments of c = a XOR b. -/
def xorCNF (a b c : Bool) : Bool :=
    forbid a b c false false true &&
    forbid a b c false true false &&
    forbid a b c true false false &&
    forbid a b c true true true

theorem xorCNF_exact (a b c : Bool) : xorCNF a b c=true ↔ c=xor a b := by
  cases a <;> cases b <;> cases c <;> decide

def parityFrom (a : Bool) : List Bool → Bool
  | [] => a
  | b::xs => parityFrom (xor a b) xs

def forcedPrefix (a : Bool) : List Bool → List Bool
  | [] => []
  | b::xs => xor a b :: forcedPrefix (xor a b) xs

/-- Unit at p0 (initial accumulator) and final unit true are external
to these successive XOR clauses, with final unit included in base. -/
def chainAccept (a : Bool) : List Bool → List Bool → Bool
  | [], [] => a
  | b::xs, z::zs => xorCNF a b z && chainAccept z xs zs
  | _,_ => false

theorem forced_chain_accept (a : Bool) (xs : List Bool) :
    chainAccept a xs (forcedPrefix a xs)=parityFrom a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    have hg : xorCNF a b (xor a b)=true := (xorCNF_exact _ _ _).mpr rfl
    simp [chainAccept,forcedPrefix,parityFrom,hg,ih]

theorem accepted_chain_parity (a : Bool) (xs zs : List Bool)
    (h : chainAccept a xs zs=true) :
    parityFrom a xs=true := by
  induction xs generalizing a zs with
  | nil =>
    cases zs with
    | nil => exact h
    | cons z zs => simp [chainAccept] at h
  | cons b xs ih =>
    cases zs with
    | nil => simp [chainAccept] at h
    | cons z zs =>
      have h2 : xorCNF a b z=true ∧ chainAccept z xs zs=true := by
        simpa [chainAccept] using h
      have he := (xorCNF_exact _ _ _).mp h2.1
      subst z
      exact ih _ _ h2.2

theorem parity_iff_chain (xs : List Bool) :
    parityFrom false xs=true ↔ ∃ zs,chainAccept false xs zs=true := by
  constructor
  · intro h
    exact ⟨forcedPrefix false xs,by rw [forced_chain_accept,h]⟩
  · rintro ⟨zs,h⟩
    exact accepted_chain_parity false xs zs h

/-- A total witnessed deterministic verifier supplies the actual
output predicate if all accepted records have the same terminal bit. -/
theorem terminal_projection {F H : Type} (Valid : F → H → Prop)
    (Output : H → Bool) (Target : F → Bool) (trace : F → H)
    (existsValid : ∀ x,Valid x (trace x))
    (correct : ∀ x h,Valid x h → Output h=Target x) :
    ∀ x, Output (trace x)=Target x := by
  intro x
  exact correct x (trace x) (existsValid x)

#print axioms xorCNF_exact
#print axioms forced_chain_accept
#print axioms accepted_chain_parity
#print axioms parity_iff_chain
#print axioms terminal_projection
end ATG.ParityTrace2566
