import Std
namespace G1964
theorem liveInherited {I : Type} (past future nextPast nextFuture : I → Prop)
    (j : I) (hPast : ∀ i, past i ∨ i = j → nextPast i)
    (hFuture : ∀ i, nextFuture i → future i)
    (i : I) (h : past i) (hf : nextFuture i) :
    (past i ∧ future i) ∧ (nextPast i ∧ nextFuture i) :=
  ⟨⟨h,hFuture i hf⟩,⟨hPast i (Or.inl h),hf⟩⟩
theorem newRetained {I : Type} (past future nextPast nextFuture : I → Prop)
    (j : I) (hPast : ∀ i, past i ∨ i = j → nextPast i)
    (i : I) (h : i = j) (hf : nextFuture i) :
    nextPast i ∧ nextFuture i :=
  ⟨hPast i (Or.inr h),hf⟩
theorem futureAgreement {I : Type} (past future : I → Prop)
    (r s : I → Option Bool)
    (hR : ∀ i, ¬ past i → r i = none)
    (hS : ∀ i, ¬ past i → s i = none)
    (same : ∀ i, past i ∧ future i → r i = s i)
    (i : I) (hf : future i) : r i = s i := by
  classical
  by_cases h : past i
  · exact same i ⟨h,hf⟩
  · rw [hR i h,hS i h]
theorem forgettingSafe {I : Type} (future nextFuture : I → Prop)
    (monotone : ∀ i, nextFuture i → future i) (i : I)
    (h : ¬ future i) : ¬ nextFuture i :=
  fun hn => h (monotone i hn)
theorem comparatorTransport {W : Type} (Accept Val Auth Clause Earlier : W → Prop)
    (partition : ∀ w, Accept w ∨ Clause w ∨ Auth w)
    (noEarlier : ∀ w, Earlier w → ¬ Accept w)
    (clauseFalse : ∀ w, Clause w → ¬ Val w) (w : W)
    (he : Earlier w) (hv : Val w) : Auth w := by
  rcases partition w with h|h|h
  · exact False.elim (noEarlier w he h)
  · exact False.elim (clauseFalse w h hv)
  · exact h
#print axioms liveInherited
#print axioms newRetained
#print axioms futureAgreement
#print axioms forgettingSafe
#print axioms comparatorTransport
end G1964
