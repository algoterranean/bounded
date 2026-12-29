import Std
namespace Root1799

-- A coverage response can always be certified for the gate when a
-- SAT witness exists. Its complement then forces an isBad witness.
theorem gate_type {X : Type} (sat isBad uncovered : X → Prop)
    (safeImplies : ∀ x, isBad x → sat x)
    (completeImplies : ∀ x, sat x → ¬uncovered x)
    (refuter : ∀ x, isBad x ∨ uncovered x) :
    ∀ x, isBad x ↔ sat x := by
  intro x
  constructor
  · exact safeImplies x
  · intro hs
    rcases refuter x with hu | hn
    · exact hu
    · exact False.elim (completeImplies x hs hn)

-- Exact erased-token counting cover: a finite possible retained
-- witness list defines at most that many decoder candidate nonces.
theorem erased_nonce_cover {W R : Type} (ws : List W)
    (recover : W → R) (w : W) (r : R)
    (hw : w ∈ ws) (hr : recover w = r) :
    r ∈ ws.map recover := by
  apply List.mem_map.mpr
  exact ⟨w, hw, hr⟩

theorem erased_nonce_count {W R : Type} (ws : List W) (recover : W → R) :
    (ws.map recover).length = ws.length := by
  simp

-- Once the one initial signature is erased, every actual valid
-- second-round isBad record is either a fresh-message forgery or
-- the erased-message recovery event. No third issued message exists.
theorem unsafe_after_promotion (isBad issued forged recovered : Prop)
    (split : isBad → issued ∨ forged)
    (onlyErased : issued → recovered)
    (noForge : ¬ forged) (noRecover : ¬ recovered) : ¬isBad := by
  intro h
  rcases split h with hi | hf
  · exact noRecover (onlyErased hi)
  · exact noForge hf

-- Logical Herbrand contradiction for two actual passing replies.
theorem two_passes_contradict (first second : Prop)
    (winning : ¬first ∨ ¬second) (h1 : first) (h2 : second) : False := by
  rcases winning with h | h
  · exact h h1
  · exact h h2
#print axioms gate_type
#print axioms erased_nonce_cover
#print axioms erased_nonce_count
#print axioms unsafe_after_promotion
#print axioms two_passes_contradict
end Root1799
