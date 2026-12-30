import L2174Source
namespace L2182
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof L2174

-- Literal refutation extension in the actual historical object calculus.
-- Extra chronological prefix atoms can be arbitrary formed formulas.
theorem prepend_refutation {n : Nat} {Γ : List (Form n)}
    (prefixAtoms old : List (Form n))
    (h : Derives Γ (.not (chain old))) :
    Derives Γ (.not (chain (prefixAtoms ++ old))) := by
  apply Derives.notI
  have hc : Derives (chain (prefixAtoms ++ old)::Γ)
      (chain (prefixAtoms ++ old)) := Derives.hyp (by simp)
  have ho : Derives (chain (prefixAtoms ++ old)::Γ) (chain old) := by
    apply chain_build
    intro p hp
    exact chain_member (prefixAtoms ++ old) p (by simp [hp]) hc
  exact Derives.notE (Derives.weak (by intro p hp; exact List.mem_cons_of_mem _ hp) h) ho

-- Old source variables are shifted by an actual substitution first.
theorem shifted_prepend {n m : Nat} {Γ : List (Form n)} (s : Sub n m)
    (prefixAtoms : List (Form m)) (old : List (Form n))
    (h : Derives Γ (.not (chain old))) :
    Derives (Γ.map (subst s)) (.not (chain (prefixAtoms ++ old.map (subst s)))) := by
  apply prepend_refutation
  have v := Derives.sub s h
  change Derives (Γ.map (subst s)) (.not (subst s (chain old))) at v
  simpa [chain_subst] using v

-- A certificate system complete for a designated history-selected key and
-- sound on both labels yields certificates for both polarities of its bit.
theorem forecast_both {X T : Type} (hard : X → Bool) (cert : X → Bool → T → Prop)
    (sound : ∀ x b t, cert x b t → b = hard x)
    (total : ∀ x, ∃ t, cert x (hard x) t) (x : X) (b : Bool) :
    (∃ t, cert x b t) ↔ hard x = b := by
  constructor
  · rintro ⟨t,ht⟩
    exact (sound x b t ht).symm
  · intro he
    obtain ⟨t,ht⟩ := total x
    exact ⟨t,he ▸ ht⟩

#print axioms prepend_refutation
#print axioms shifted_prepend
#print axioms forecast_both
end L2182
