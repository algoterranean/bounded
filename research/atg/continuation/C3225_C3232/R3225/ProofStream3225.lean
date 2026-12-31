import Std
namespace ATG.ProofStream3225

def InfiniteNat (A : Nat → Prop) : Prop := ∀ N, ∃ n, N ≤ n ∧ A n

/-- At a failed extension, any fixed cap is eventually absent on the old infinite mask. -/
theorem failed_extension {A : Nat → Prop} {G : Nat → Nat → Prop}
    (hFail : ∀ k, ¬ InfiniteNat (fun n => A n ∧ G k n)) :
    ∀ k, ∃ N, ∀ n, N ≤ n → A n → ¬ G k n := by
  classical
  intro k
  apply Classical.byContradiction
  intro hn
  apply hFail k
  intro N
  apply Classical.byContradiction
  intro hn'
  exact hn ⟨N,fun n hnA hA hg => hn' ⟨n,hnA,hA,hg⟩⟩

/-- Increasing lower witness bounds imply simultaneous no-proof statements. -/
theorem hard_stream {A : Nat → Prop} {Legal Sat : Nat → Prop}
    {Short : Nat → Nat → Prop}
    (hFail : ∀ k, ¬ InfiniteNat
      (fun n => A n ∧ (¬ Legal n ∨ Sat n ∨ Short k n))) :
    ∀ k, ∃ N, ∀ n, N ≤ n → A n → Legal n ∧ ¬ Sat n ∧ ¬ Short k n := by
  classical
  intro k
  rcases failed_extension hFail k with ⟨N,hN⟩
  refine ⟨N,?_⟩
  intro n hn ha
  have h := hN n hn ha
  exact ⟨Classical.byContradiction (fun hl => h (.inl hl)),
    fun hs => h (.inr (.inl hs)), fun hp => h (.inr (.inr hp))⟩

/-- Bound search selection in a substructure is enough for a fixed negative. -/
theorem negative_selection {F W : Type} (Sat : F → Prop)
    (Prf : F → W → Prop) (legal : F → Prop)
    (select : F → W) (good : ∀ f, legal f → Sat f ∨ Prf f (select f)) :
    ∀ f, legal f → ¬ Sat f → ∃ w, Prf f w := by
  intro f hlegal hneg
  rcases good f hlegal with hp | hq
  · exact False.elim (hneg hp)
  · exact ⟨select f,hq⟩

/-- A persistent failed finite-prefix node retains all prior constraints on its mask. -/
theorem prefix_constraint {α : Type} (A₀ : α → Prop) (G : Nat → α → Prop)
    (A : Nat → α → Prop) (h0 : ∀ n, A 0 n ↔ A₀ n)
    (hstep : ∀ j n, A (j+1) n ↔ A j n ∧ G j n) :
    ∀ j n, A j n → A₀ n ∧ ∀ i, i < j → G i n := by
  intro j
  induction j with
  | zero =>
    intro n hn
    exact ⟨(h0 n).mp hn,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ j ih =>
    intro n hn
    have h := (hstep j n).mp hn
    have hprev := ih n h.1
    refine ⟨hprev.1,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|he
    · exact hprev.2 i ht
    · simpa [he] using h.2

#print axioms failed_extension
#print axioms hard_stream
#print axioms negative_selection
#print axioms prefix_constraint
end ATG.ProofStream3225
