import Std
namespace PairImmunity2723

variable {X : Type}

def Pure (NP : (X→Prop)→Prop) (size : X→Nat) (A B : X→Prop) : Prop :=
  ∀ L,NP L→(∀ x,L x→¬A x ∧ ¬B x)→∃ N,∀ x,L x→size x≤N

def Mixed (NP : (X→Prop)→Prop) (size : X→Nat) (A B : X→Prop) : Prop :=
  ∀ L,NP L→(∀ x,L x→¬B x)→∃ N,∀ x,L x→¬A x→size x≤N

def MaxLeft (NP : (X→Prop)→Prop) (size : X→Nat) (A B : X→Prop) : Prop :=
  ∀ L,NP L→(∀ x,A x→L x)→(∀ x,L x→¬B x)→
    ∃ N,∀ x,L x→¬A x→size x≤N

/-- Maximality among NP supersets of the SAT side, modulo bounded size.
This is inclusion maximality, not any many-one degree property. -/
theorem mixed_maximal (NP : (X→Prop)→Prop) (size : X→Nat) (A B : X→Prop)
    (hA : NP A) (unionClosed : ∀ P Q,NP P→NP Q→NP (fun x=>P x∨Q x))
    (disj : ∀ x,A x→¬B x) :
    Mixed NP size A B ↔ MaxLeft NP size A B := by
  constructor
  · intro h L hn _ hd
    exact h L hn hd
  · intro h L hn hd
    obtain ⟨N,hN⟩:=h (fun x=>A x∨L x) (unionClosed _ _ hA hn)
      (fun _ ha=>Or.inl ha) (fun x hx=>hx.elim (disj x) (hd x))
    exact ⟨N,fun x hl ha=>hN x (Or.inr hl) ha⟩

theorem mixed_pure (NP : (X→Prop)→Prop) (size : X→Nat) (A B : X→Prop)
    (h : Mixed NP size A B) : Pure NP size A B := by
  intro L hn hs
  obtain ⟨N,hN⟩:=h L hn (fun x hx=>(hs x hx).2)
  exact ⟨N,fun x hx=>hN x hx (hs x hx).1⟩

/-- Any P separator of the disjoint NP pair agrees with A except on a
bounded-size exception set under Mixed. Finite variation closure, on
actual binary encodings, then makes A itself polynomial-time. -/
theorem mixed_separator
    (NP P : (X→Prop)→Prop) (size : X→Nat) (A B S : X→Prop)
    (pInNP : ∀ L,P L→NP L)
    (finiteVariation : ∀ U V, P U →
      (∃ N,∀ x,N<size x→(U x↔V x))→P V)
    (hm : Mixed NP size A B) (hS : P S)
    (hA : ∀ x,A x→S x) (hB : ∀ x,S x→¬B x) :
    P A := by
  obtain ⟨N,hN⟩:=hm S (pInNP S hS) hB
  apply finiteVariation S A hS
  refine ⟨N,?_⟩
  intro x hx
  constructor
  · intro hs
    by_cases ha:A x
    · exact ha
    · have h:=hN x hs ha
      omega
  · exact hA x

/-- Same promise degrees do not determine the unpromised gap. -/
def tagA (A : X→Prop) (x : Bool×X) : Prop := x.1=false ∧ A x.2
def tagB (B : X→Prop) (x : Bool×X) : Prop := x.1=false ∧ B x.2
def reserve (x : Bool×X) : Prop := x.1=true

theorem tag_reduction (A B : X→Prop) :
    (∀ x,A x→tagA A (false,x)) ∧
    (∀ x,B x→tagB B (false,x)) ∧
    (∀ x,tagA A x→A x.2) ∧
    (∀ x,tagB B x→B x.2) :=
  ⟨fun _ h=>⟨rfl,h⟩,fun _ h=>⟨rfl,h⟩,fun _ h=>h.2,fun _ h=>h.2⟩

theorem tagged_gap (NP : (Bool×X→Prop)→Prop) (size : Bool×X→Nat)
    (A B : X→Prop) (hNP : NP reserve)
    (hInf : ∀ N,∃ x,N<size (true,x)) :
    ¬Pure NP size (tagA A) (tagB B) := by
  intro h
  obtain ⟨N,hN⟩:=h reserve hNP (fun x hx=>by
    have he:x.1=true:=hx
    simp [tagA,tagB,he])
  obtain ⟨x,hx⟩:=hInf N
  exact (Nat.not_lt_of_ge (hN (true,x) rfl)) hx

theorem tagged_not_mixed (NP : (Bool×X→Prop)→Prop) (size : Bool×X→Nat)
    (A B : X→Prop) (hNP : NP reserve)
    (hInf : ∀ N,∃ x,N<size (true,x)) :
    ¬Mixed NP size (tagA A) (tagB B) :=
  fun h=>tagged_gap NP size A B hNP hInf (mixed_pure _ _ _ _ h)

-- Even an actual all-taut output generator may be hard infinitely often
-- without its all-output verifier being sound. This kernel checks the
-- elementary quantifier implication and its failure (not EF hardness).
theorem io_not_all :
    (∀ N:Nat,∃ n,N≤n ∧ n%2=1) ∧ ¬(∀ n:Nat,n%2=1) := by
  constructor
  · intro N; exact ⟨2*N+1,by omega,by omega⟩
  · intro h; have := h 0; omega

theorem generator_sound_requires_all {F : Type}
    (g : Nat→F) (H : F→Prop)
    (sound : ∀ φ,(∃ n,φ=g n)→H φ) :
    ∀ n,H (g n) :=
  fun n=>sound _ ⟨n,rfl⟩

/-- Explicit unary proof variables alone prevent a size argument that
concludes a projected proof always fits the old cap. -/
theorem cap_barrier (rowCap guardVar guardSize pairSize proofSize : Nat)
    (hVar : rowCap≤guardVar)
    (hGuard : guardVar≤guardSize) (hPair : guardSize<pairSize)
    (hProof : pairSize≤proofSize) :
    rowCap<proofSize := by omega

#print axioms mixed_maximal
#print axioms mixed_pure
#print axioms mixed_separator
#print axioms tag_reduction
#print axioms tagged_gap
#print axioms tagged_not_mixed
#print axioms io_not_all
#print axioms generator_sound_requires_all
#print axioms cap_barrier
end PairImmunity2723
