import Std

namespace SemanticDichotomy2715

variable {Formula Prefix : Type}
def unbounded (len : Formula→Nat) (L : Formula→Prop) : Prop :=
  ∀ N,∃ φ,L φ ∧ N≤len φ

def hard (taut hasSmall : Formula→Prop) (φ : Formula) : Prop :=
  taut φ ∧ ¬hasSmall φ

def rowCert (reach : Nat→Prefix→Prop) (row : Nat→Prefix→Formula)
    (guard : Nat→Formula) (hasSmall : Formula→Prop) (φ : Formula) : Prop :=
  ∃ n p, reach n p ∧ hasSmall (guard n) ∧ φ=row n p

def guardCert (reach : Nat→Prefix→Prop) (guard : Nat→Formula)
    (cutoff : Nat) (φ : Formula) : Prop :=
  ∃ n p, cutoff≤n ∧ reach n p ∧ φ=guard n

theorem row_sound (reach : Nat→Prefix→Prop) (row : Nat→Prefix→Formula)
    (guard : Nat→Formula) (taut hasSmall : Formula→Prop)
    (h : ∀ n p,reach n p→hard taut hasSmall (row n p)) :
    ∀ φ,rowCert reach row guard hasSmall φ→hard taut hasSmall φ := by
  rintro φ ⟨n,p,hp,_,rfl⟩
  exact h n p hp

/-- Pure semantic finite-exhaustion dichotomy. The two languages have
polynomial verifiers in the actual application: either legal prefix plus
short guard proof, or unary guard index plus legal predecessor prefix. -/
theorem dichotomy
    (len : Formula→Nat) (reach : Nat→Prefix→Prop) (row : Nat→Prefix→Formula)
    (guard : Nat→Formula) (taut hasSmall : Formula→Prop)
    (hReach : ∀ N,∃ n p,N≤n ∧ reach n p)
    (hRowLen : ∀ n p,reach n p→n≤len (row n p))
    (hGuardLen : ∀ n,n≤len (guard n))
    (hRowHard : ∀ n p,reach n p→hard taut hasSmall (row n p))
    (hGuardTaut : ∀ n,taut (guard n)) :
    (unbounded len (rowCert reach row guard hasSmall) ∧
      ∀ φ,rowCert reach row guard hasSmall φ→hard taut hasSmall φ) ∨
    ∃ N,unbounded len (guardCert reach guard N) ∧
      ∀ φ,guardCert reach guard N φ→hard taut hasSmall φ := by
  classical
  by_cases hc : ∀ N,∃ n p,N≤n ∧ reach n p ∧ hasSmall (guard n)
  · left
    constructor
    · intro N
      obtain ⟨n,p,hn,hp,hsmall⟩:=hc N
      exact ⟨row n p,⟨n,p,hp,hsmall,rfl⟩,Nat.le_trans hn (hRowLen n p hp)⟩
    · exact row_sound reach row guard taut hasSmall hRowHard
  · right
    have he : ∃ N,∀ n p,N≤n→reach n p→¬hasSmall (guard n) := by
      apply Classical.byContradiction
      intro h
      apply hc
      intro N
      apply Classical.byContradiction
      intro hN
      apply h
      refine ⟨N,?_⟩
      intro n p hn hp hs
      exact hN ⟨n,p,hn,hp,hs⟩
    obtain ⟨N,hN⟩:=he
    refine ⟨N,?_,?_⟩
    · intro M
      obtain ⟨n,p,hn,hp⟩:=hReach (max M N)
      exact ⟨guard n,⟨n,p,Nat.le_trans (Nat.le_max_right _ _) hn,hp,rfl⟩,
        Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) hn) (hGuardLen n)⟩
    · rintro φ ⟨n,p,hn,hp,rfl⟩
      exact ⟨hGuardTaut n,hN n p hn hp⟩

/-- A semantic mixed no-certification premise rules out the terminal
mixed-language case without assuming all accepted formulas taut. -/
def noMixed (NP : (Formula→Prop)→Prop) (len : Formula→Nat)
    (taut hasSmall : Formula→Prop) : Prop :=
  ∀ L,NP L→(∀ φ,L φ→¬hasSmall φ)→
    ¬unbounded len (fun φ=>L φ ∧ taut φ)

def noPure (NP : (Formula→Prop)→Prop) (len : Formula→Nat)
    (taut hasSmall : Formula→Prop) : Prop :=
  ∀ L,NP L→(∀ φ,L φ→hard taut hasSmall φ)→¬unbounded len L

theorem mixed_implies_pure (NP : (Formula→Prop)→Prop) (len : Formula→Nat)
    (taut hasSmall : Formula→Prop) (h : noMixed NP len taut hasSmall) :
    noPure NP len taut hasSmall := by
  intro L hn hs hu
  apply h L hn (fun φ hφ=>(hs φ hφ).2)
  intro N
  obtain ⟨φ,hφ,hl⟩:=hu N
  exact ⟨φ,⟨hφ,(hs φ hφ).1⟩,hl⟩

theorem terminal_obstruction (NP : (Formula→Prop)→Prop) (len : Formula→Nat)
    (taut hasSmall : Formula→Prop) (h : noMixed NP len taut hasSmall)
    (cert : Formula→Prop) (hc : NP cert)
    (hs : ∀φ,cert φ→¬hasSmall φ) :
    ¬unbounded len (fun φ=>cert φ∧taut φ) :=
  h cert hc hs

theorem NP_immunity_obstruction
    (NP : (Formula→Prop)→Prop) (len : Formula→Nat)
    (reach : Nat→Prefix→Prop) (row : Nat→Prefix→Formula)
    (guard : Nat→Formula) (taut hasSmall : Formula→Prop)
    (hReach : ∀ N,∃ n p,N≤n ∧ reach n p)
    (hRowLen : ∀ n p,reach n p→n≤len (row n p))
    (hGuardLen : ∀ n,n≤len (guard n))
    (hRowHard : ∀ n p,reach n p→hard taut hasSmall (row n p))
    (hGuardTaut : ∀ n,taut (guard n))
    (hNProw : NP (rowCert reach row guard hasSmall))
    (hNPguard : ∀ N,NP (guardCert reach guard N)) :
    ¬noPure NP len taut hasSmall := by
  intro him
  rcases dichotomy len reach row guard taut hasSmall hReach hRowLen hGuardLen hRowHard hGuardTaut with h|⟨N,h,hs⟩
  · exact (him _ hNProw h.2) h.1
  · exact (him _ (hNPguard N) hs) h

#print axioms row_sound
#print axioms dichotomy
#print axioms mixed_implies_pure
#print axioms terminal_obstruction
#print axioms NP_immunity_obstruction
end SemanticDichotomy2715
