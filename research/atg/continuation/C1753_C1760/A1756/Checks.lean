import Std
namespace A1756

theorem guard_forbids_bad {A Z : Type}
    (Guard : Prop) (Bad : A → Prop) (J : Z → Prop)
    (hGuard : Guard) (hProof : ∀ a, Guard → Bad a → ∃ z, J z)
    (hOmit : ∀ z, ¬ J z) : ∀ a, ¬ Bad a := by
  intro a hBad
  obtain ⟨z,hz⟩ := hProof a hGuard hBad
  exact hOmit z hz

theorem signed_aggregate_forbids_bad {A W : Type}
    (Bad : A → Prop) (KVal : W → Prop)
    (compile : A → W) (hc : ∀ a, Bad a → KVal (compile a))
    (hSafe : ∀ w, ¬ KVal w) : ∀ a, ¬ Bad a := by
  intro a ha
  exact hSafe _ (hc a ha)

theorem padding_excludes_self (widthK widthF W : Nat)
    (hk : W < widthK) (hf : widthF ≤ W) : widthF ≠ widthK := by omega

theorem cutoff_grade_descent (g j h : Nat)
    (hJ : j < g) (hH : h < j) : h < g := by omega

-- If the guard's decoded pair is only bounded by b, it need not descend.
theorem no_descent_from_cutoff : ∃ g j h b : Nat,
    g < j ∧ h ≤ b ∧ ¬ h < j := by
  exact ⟨1,2,3,4,by decide,by decide,by decide⟩

end A1756
