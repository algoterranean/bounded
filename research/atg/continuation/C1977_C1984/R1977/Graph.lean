import Std
namespace R1977

theorem newKnownCandidate {W : Type} (le lt : W → W → Prop)
    (best z reconstructed : W)
    (hMin : le best reconstructed)
    (hReconstruct : le reconstructed z)
    (hChallenge : lt z best)
    (hTrans : ∀ a b c, le a b → le b c → le a c)
    (hAsym : ∀ a b, le a b → ¬lt b a) : False :=
  hAsym best z (hTrans best reconstructed z hMin hReconstruct) hChallenge

theorem someEdgeChanged {E : Type} (uses changed : E → Prop)
    (badIfNone : (∀ e, uses e → ¬changed e) → False) :
    ¬(∀ e, uses e → ¬changed e) := badIfNone

theorem localFirstDifference (raw stored : Nat → Bool) (group : Nat → Nat) (i : Nat)
    (before : ∀ j, j < i → raw j = stored j)
    (h0 : raw i = false) (h1 : stored i = true) :
    (∀ j, j < i → group j = group i → raw j = stored j) ∧
       raw i = false ∧ stored i = true :=
  ⟨fun j hj _ => before j hj, h0, h1⟩

theorem additiveStep (a b c d : Nat) (ha : a < b) (hc : c ≤ d) :
    a+c < b+d := by omega

theorem budgetBound (budget used remaining : Nat) (h : used+remaining ≤ budget) :
    used ≤ budget := by omega

theorem reconstructSafe {W P : Type} (val : W → Prop) (validPath : P → Prop)
    (reconstruct : P → W) (h : ∀ p, validPath p → val (reconstruct p))
    (p : P) (hp : validPath p) : val (reconstruct p) := h p hp

#print axioms newKnownCandidate
#print axioms someEdgeChanged
#print axioms localFirstDifference
#print axioms additiveStep
#print axioms budgetBound
#print axioms reconstructSafe
end R1977
