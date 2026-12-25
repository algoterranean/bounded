import PaperIPMMLayerObstruction

/-! Separate families have separate simultaneous switching events.
A common restriction is found by a genuine union bound over the
number of parents, not by combining all their children into one event. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {N k J l s r m : Nat}

theorem union_bad_card (F : Fin m→Family N k J) :
    Fintype.card {R : Restriction N k l // ∃ i,Bad (F i) s r R}≤
      ∑ i : Fin m,Fintype.card (BadR (Bad (F i) s r : Restriction N k l→Prop)) := by
  let f : {R : Restriction N k l // ∃ i,Bad (F i) s r R}→
      (Σ i : Fin m,BadR (Bad (F i) s r : Restriction N k l→Prop)) :=
      fun R=>⟨R.property.choose,⟨R.val,R.property.choose_spec⟩⟩
  have hf : Function.Injective f := by
    intro R S he
    apply Subtype.ext
    exact congrArg (fun x : (Σ i : Fin m,BadR (Bad (F i) s r : Restriction N k l→Prop))=>x.2.val) he
  have h:=Fintype.card_le_of_injective f hf
  rwa [Fintype.card_sigma] at h

theorem union_bad_scale (F : Fin m→Family N k J) (hl:0<l) (hroom:2*(r*s)*(r*s)≤l)
    (hs:s≤l) (hN:l≤N) :
    Fintype.card {R : Restriction N k l // ∃ i,Bad (F i) s r R}*(N+1-s)^s ≤
      m*Fintype.card (Restriction N k l)*scaleNumerator k J l r s := by
  calc
    _ ≤ (∑ i : Fin m,Fintype.card (BadR (Bad (F i) s r : Restriction N k l→Prop)))*(N+1-s)^s :=
      Nat.mul_le_mul_right _ (union_bad_card F)
    _ = ∑ i : Fin m,Fintype.card (BadR (Bad (F i) s r : Restriction N k l→Prop))*(N+1-s)^s := by rw [Finset.sum_mul]
    _ ≤ ∑ _i : Fin m,Fintype.card (Restriction N k l)*scaleNumerator k J l r s :=
      Finset.sum_le_sum (fun i _=>bad_scale_bound (F i) hl hroom hs hN)
    _ = _ := by simp [Nat.mul_assoc]

theorem exists_common_pinned_good (root : Fin N) (F : Fin m→Family N k J) (hl:0<l) (hroom:2*(r*s)*(r*s)≤l)
    (hs:s≤l) (hN:l≤N) (hscale:N*m*scaleNumerator k J l r s<(N+1-s)^s) :
    ∃ R : Restriction N k l,root∈R.live 0 ∧ ∀ i,¬Bad (F i) s r R := by
  by_contra! hn
  let f : PinnedRestriction root k l→{R : Restriction N k l // ∃ i,Bad (F i) s r R}:=fun R=>⟨R.val,hn _ R.property⟩
  have hi:Function.Injective f:=fun R S h=>Subtype.ext (congrArg (fun x : {R : Restriction N k l // ∃ i,Bad (F i) s r R}=>x.val) h)
  have hc:=Fintype.card_le_of_injective f hi
  have hp:=pinned_restriction_count (k:=k) root hl
  have h:=union_bad_scale F hl hroom hs hN
  have h1:=Nat.mul_le_mul_left N (Nat.mul_le_mul_right ((N+1-s)^s) hc)
  have h2:=Nat.mul_le_mul_right ((N+1-s)^s) hp
  have h3:=Nat.mul_le_mul_left N h
  have H : Fintype.card (Restriction N k l)*(N+1-s)^s ≤ Fintype.card (Restriction N k l)*(N*m*scaleNumerator k J l r s) := by
    calc
      _ ≤ _ := h2
      _ = N*(Fintype.card (PinnedRestriction root k l)*(N+1-s)^s) := by ring
      _ ≤ _ := h1
      _ ≤ _ := h3
      _ = _ := by ring
  exact (Nat.not_lt_of_ge H) (Nat.mul_lt_mul_of_pos_left hscale (restriction_positive N k l hN))

#print axioms union_bad_card
#print axioms union_bad_scale
#print axioms exists_common_pinned_good
end
end PaperI.PMM
