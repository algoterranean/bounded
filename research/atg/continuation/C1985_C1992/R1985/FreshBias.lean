import Std
namespace R1985

def predicts (terminal : Option Bool) : Bool := terminal.getD false

theorem correctTerminalPredicts (terminal : Option Bool) (b : Bool)
    (h : terminal = some b) : predicts terminal = b := by
  simp [predicts,h]

theorem falsePolarityNoWitness {W : Type} (val : W → Prop)
    (ambientNone : ∀ w, ¬val w) : ¬∃ w,val w := by
  intro h
  obtain ⟨w,hw⟩ := h
  exact ambientNone w hw

theorem badHistory (elapsed bytes cutoff : Nat) (charged : elapsed ≤ bytes)
    (outputBound : bytes ≤ cutoff) (bad : ¬elapsed ≤ cutoff) : False :=
  bad (Nat.le_trans charged outputBound)

theorem countsBound (total goodTerminal correctPredict : Nat)
    (h1 : goodTerminal ≤ correctPredict) (h2 : correctPredict ≤ total) :
    total-correctPredict ≤ total-goodTerminal := by omega

theorem discreteBias (total realYes randomYes : Nat)
    (hu : randomYes ≤ total)
    (hAdv : realYes ≤ randomYes+1) :
    realYes+(total-randomYes) ≤ total+1 := by omega

theorem cutoffMonotone (base k r : Nat) (hb : 1 ≤ base) (hk : r ≤ k) :
    base^r ≤ base^k := Nat.pow_le_pow_right hb hk

#print axioms correctTerminalPredicts
#print axioms falsePolarityNoWitness
#print axioms badHistory
#print axioms countsBound
#print axioms discreteBias
#print axioms cutoffMonotone
end R1985
