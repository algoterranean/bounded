import Std
namespace ATG.PaperII.AffineRoster1641
/-- An actual proof-visible partition into a protected route or output
of a certified finite coordinate chart. -/
theorem certified_range_funnel {W B C : Type} (Val : W → Prop)
    (Target : B → Prop) (Guard : W → Prop) (transport : W → W)
    (chart : C → W) (coordinate : W → C)
    (route : ∀ w, Val w → (∃ b, Target b) ∨ Guard w)
    (valid : ∀ w, Val w → Guard w → Val (transport w))
    (rangeProof : ∀ w, Guard w → transport w = chart (coordinate w))
    (omitted : ¬∃ b, Target b) (actual : ∃ w, Val w) :
    ∃ c, Val (chart c) := by
  obtain ⟨w, hw⟩ := actual
  rcases route w hw with h|h
  · exact False.elim (omitted h)
  · refine ⟨coordinate w, ?_⟩
    rw [←rangeProof w h]
    exact valid w hw h

/-- A source can read all n inputs but emit a rank-one (binary) image.
No reliance on a sparse read bound. -/
def parity : List Bool → Bool
  | [] => false
  | b :: bs => Bool.xor b (parity bs)

def output (n : Nat) (xs : List Bool) : List Bool :=
  List.replicate n (parity xs)

theorem parity_range (n : Nat) (xs : List Bool) :
    output n xs = List.replicate n false ∨
    output n xs = List.replicate n true := by
  cases h : parity xs <;> simp [output,h]

theorem empty_range_relative {W B C : Type} (Val : W → Prop)
    (Target : B → Prop) (Guard : W → Prop) (transport : W → W)
    (chart : C → W) (coordinate : W → C)
    (route : ∀ w, Val w → (∃ b, Target b) ∨ Guard w)
    (valid : ∀ w, Val w → Guard w → Val (transport w))
    (rangeProof : ∀ w, Guard w → transport w = chart (coordinate w))
    (empty : ∀ c, ¬Val (chart c)) :
    ∀ w, Val w → ∃ b, Target b := by
  intro w hw
  rcases route w hw with h|h
  · exact h
  · have q := valid w hw h
    rw [rangeProof w h] at q
    exact False.elim (empty _ q)

#print axioms certified_range_funnel
#print axioms parity_range
#print axioms empty_range_relative
end ATG.PaperII.AffineRoster1641
