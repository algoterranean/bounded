import Std
namespace A1821
variable {F W K S : Type}

theorem reflection_safety
    (Val : F → W → Prop) (Sig : K → F → S → Prop)
    (RawRef : K → F → F) (build : K → F → S → W → W)
    (project : ∀ k f s w, Sig k f s → Val f w → Val (RawRef k f) (build k f s w))
    (q : K) (safe : ∀ f s w, Sig q f s → Val f w → False) :
    ∀ k f s τ w, Sig k f s → Sig q (RawRef k f) τ → Val f w → False := by
  intro k f s τ w hs hτ hw
  exact safe _ _ _ hτ (project k f s w hs hw)

theorem old_domain_complete
    (Neg : F → Prop) (Old : F → Prop) (Sig : K → F → S → Prop)
    (Named : K → Prop) (RawRef : K → F → F) (q : K)
    (child : ∀ f, Old f → Neg f → ∃ k s, Named k ∧ Sig k f s)
    (master : ∀ k, Named k → ∀ f, ∃ τ, Sig q (RawRef k f) τ) :
    ∀ f, Old f → Neg f → ∃ k s τ, Sig k f s ∧ Sig q (RawRef k f) τ := by
  intro f ho hn
  obtain ⟨k,s,hk,hs⟩ := child f ho hn
  obtain ⟨τ,hτ⟩ := master k hk f
  exact ⟨k,s,τ,hs,hτ⟩

theorem finite_master_prefix (i j : Nat) (h : i<j) : i+1≤j := by omega
end A1821
