import PaperIPMMScale

/-! Preserve a specified actual input endpoint when restricting PMM.
A particularly simple safe count loses at most a factor N rather than
the sharper N/l. It suffices with the corresponding stronger margin. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {N k J l s r : Nat}

def PinnedChoice (a : Fin N) (l : Nat) := {S : Choice N l // a∈S.val}
def PinnedRestriction (a : Fin N) (k l : Nat) := {R : Restriction N k l // a∈R.live 0}
instance (a : Fin N) : Fintype (PinnedChoice a l) := by unfold PinnedChoice;infer_instance
instance (a : Fin N) : Fintype (PinnedRestriction a k l) := by unfold PinnedRestriction;infer_instance

theorem pinned_choice_bound (a : Fin N) (hl:0<l) :
    N.choose l≤N*Fintype.card (PinnedChoice a l) := by
  classical
  have hne (S : Choice N l):S.val.Nonempty:=Finset.card_pos.mp (by rw [S.property];exact hl)
  let v (S : Choice N l):Fin N:=(hne S).choose
  let change (S : Choice N l) : Finset (Fin N):=S.val.map (Equiv.swap (v S) a).toEmbedding
  have hmem (S : Choice N l):a∈change S := Finset.mem_map.mpr ⟨v S,(hne S).choose_spec,Equiv.swap_apply_left _ _⟩
  let f : Choice N l→Fin N × PinnedChoice a l:=fun S=>⟨v S,⟨⟨change S,by simp [change,S.property]⟩,hmem S⟩⟩
  have hi:Function.Injective f := by
    intro S T h
    have hv:v S=v T:=congrArg Prod.fst h
    have he:change S=change T:=congrArg (fun x : Fin N × PinnedChoice a l=>x.2.val.val) h
    unfold change at he
    rw [←hv] at he
    apply Subtype.ext
    exact Finset.map_injective _ he
  have hc:=Fintype.card_le_of_injective f hi
  rwa [choice_count,Fintype.card_prod,Fintype.card_fin] at hc

def pinnedIncidenceEquiv (a : Fin N) : (Graph N k × PinnedChoice a l) ≃ (Σ R : PinnedRestriction a k l,Completion R.val) where
  toFun x:=⟨⟨restrictGraph x.1 x.2.val,by change a∈propagated x.1 x.2.val 0;simpa [propagated,frame] using x.2.property⟩,⟨x.1,restrictGraph_compatible _ _⟩⟩
  invFun x:=⟨x.2.val,⟨fromRestriction x.2.val ⟨x.1.val,x.2.property⟩,x.1.property⟩⟩
  left_inv x:=by
    apply Prod.ext
    · rfl
    · apply Subtype.ext;exact initial_free_exact x.1 x.2.val
  right_inv x:=by
    obtain ⟨R,H⟩:=x
    have h:=restriction_recovered H
    apply Sigma.ext
    · exact Subtype.ext h
    · change HEq (⟨H.val,restrictGraph_compatible H.val (freeChoice H)⟩ : Completion (restrictGraph H.val (freeChoice H))) H
      have aux : ∀ (A B : Restriction N k l) (h:A=B) (x : Completion A) (y : Completion B),x.val=y.val→HEq x y := by
        intro A B h x y hv
        subst B
        exact heq_of_eq (Subtype.ext hv)
      exact aux _ _ h _ _ rfl

theorem pinned_incidence_count (a : Fin N) :
    Fintype.card (PinnedRestriction a k l)*l.factorial^k=
      N.factorial^k*Fintype.card (PinnedChoice a l) := by
  have h:=Fintype.card_congr (pinnedIncidenceEquiv (k:=k) (l:=l) a)
  rw [Fintype.card_prod,Fintype.card_sigma] at h
  simp only [completion_count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  simpa [graph_count,Fintype.card_perm] using h.symm

theorem pinned_restriction_count (a : Fin N) (hl:0<l) :
    Fintype.card (Restriction N k l)≤N*Fintype.card (PinnedRestriction a k l) := by
  have h:=pinned_incidence_count (k:=k) (l:=l) a
  have hg:=incidence_count (N:=N) (l:=l) (k:=k)
  have hc:=pinned_choice_bound a hl
  refine Nat.le_of_mul_le_mul_right ?_ (show 0<l.factorial^k from Nat.pow_pos (Nat.factorial_pos l))
  calc
    _ = N.factorial^k*N.choose l:=hg
    _ ≤ N.factorial^k*(N*Fintype.card (PinnedChoice a l)):=Nat.mul_le_mul_left _ hc
    _ = N*(Fintype.card (PinnedRestriction a k l)*l.factorial^k):=by rw [h];ring
    _ = _:=by ring

theorem exists_pinned_good (a : Fin N) (F : Family N k J) (hl:0<l) (hroom:2*(r*s)*(r*s)≤l)
    (hs:s≤l) (hN:l≤N) (hscale:N*scaleNumerator k J l r s<(N+1-s)^s) :
    ∃ R : Restriction N k l,a∈R.live 0 ∧ ¬Bad F s r R := by
  by_contra! hn
  let f : PinnedRestriction a k l→BadR (Bad F s r : Restriction N k l→Prop):=fun R=>⟨R.val,hn _ R.property⟩
  have hi:Function.Injective f:=fun R S h=>Subtype.ext (congrArg (fun x : BadR (Bad F s r : Restriction N k l→Prop)=>x.val) h)
  have hc:=Fintype.card_le_of_injective f hi
  have hp:=pinned_restriction_count (k:=k) a hl
  have h:=bad_scale_bound (l:=l) F hl hroom hs hN
  have h1:=Nat.mul_le_mul_left N (Nat.mul_le_mul_right ((N+1-s)^s) hc)
  have h2:=Nat.mul_le_mul_right ((N+1-s)^s) hp
  have h3:=Nat.mul_le_mul_left N h
  have H : Fintype.card (Restriction N k l)*(N+1-s)^s ≤ Fintype.card (Restriction N k l)*(N*scaleNumerator k J l r s) := by
    calc
      _ ≤ _ := h2
      _ = N*(Fintype.card (PinnedRestriction a k l)*(N+1-s)^s) := by ring
      _ ≤ _ := h1
      _ ≤ _ := h3
      _ = _ := by ring
  exact (Nat.not_lt_of_ge H) (Nat.mul_lt_mul_of_pos_left hscale (restriction_positive N k l hN))

#print axioms pinned_choice_bound
#print axioms pinned_incidence_count
#print axioms pinned_restriction_count
#print axioms exists_pinned_good
end
end PaperI.PMM
