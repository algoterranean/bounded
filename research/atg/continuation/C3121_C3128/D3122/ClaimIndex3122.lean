import Std
namespace ATG.ClaimIndex3122

def rawLen (k C V : Nat) := 27+12*k*k+189*k+3*V+6*C
def gateTime (k C V : Nat) := 36+17*k*k+233*k+4*V+8*C

theorem raw_none_step (k C V : Nat) :
    rawLen (k+1) C V = rawLen k C V + 24*(k+2)+120+33 := by
  unfold rawLen
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem raw_claim_step (k C V : Nat) :
    rawLen (k+1) (C+1) (V+(k+2)) =
    rawLen k C V + 24*(k+2)+120+24+(3*(k+2)+15) := by
  unfold rawLen
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem gate_none_step (k C V : Nat) :
    gateTime (k+1) C V = gateTime k C V + 34*(k+2)+149+33 := by
  unfold gateTime
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem gate_claim_step (k C V : Nat) :
    gateTime (k+1) (C+1) (V+(k+2)) =
    gateTime k C V + 34*(k+2)+149+24+(4*(k+2)+17) := by
  unfold gateTime
  simp only [Nat.mul_add,Nat.add_mul]
  omega

-- Allowed truth rows must satisfy the proof claim. Every accepted
-- sign transition has the identical next state; no sign bit retained.
def signStep (next : Nat) (allowed : Bool) (claim : Option Bool)
    (v : Bool) : Option Nat :=
  if allowed && (match claim with | none => false | some c => c != v)
  then none else some next

theorem accepted_same_step (next : Nat) (allowed : Bool) (claim : Option Bool)
    (a b : Bool) (ha : signStep next allowed claim a ≠ none)
    (hb : signStep next allowed claim b ≠ none) :
    signStep next allowed claim a = signStep next allowed claim b := by
  cases allowed <;> cases claim <;> cases a <;> cases b <;>
    simp_all [signStep] <;> split at * <;> simp_all

-- Distinct claim positions can share count & weighted total.
theorem aggregate_collision :
    rawLen 4 2 (2+5)=rawLen 4 2 (3+4) ∧
    gateTime 4 2 (2+5)=gateTime 4 2 (3+4) := by decide

theorem claim_summary_injective {S T : Type} (f : S → T) (read : T → Nat → Bool)
    (v : S → Nat → Bool)
    (exact : ∀ s j, read (f s) j = v s j)
    (sep : ∀ s u, (∀ j, v s j=v u j) → s=u)
    (s u : S) (h : f s=f u) : s=u := by
  apply sep
  intro j
  rw [← exact s j,← exact u j,h]

#print axioms raw_none_step
#print axioms raw_claim_step
#print axioms gate_none_step
#print axioms gate_claim_step
#print axioms accepted_same_step
#print axioms aggregate_collision
#print axioms claim_summary_injective
end ClaimIndex3122
