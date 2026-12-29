import Std
namespace A2325

def errPair (x y : Bool) := xor (x && y) (x && !y)

theorem signed_cancel (x y : Bool) : errPair x y = x := by
  cases x <;> cases y <;> decide

theorem all_true_implies_zero {S T : Type} (E : S → T) (H : T → Bool)
    (zero : T) (hz : H zero=false) (s : S) (h : E s=zero) : H (E s)=false := by
  rw [h,hz]

theorem signed_relaxation_retains {W R : Type} (E : W → R) (good : W → Prop)
    (zero : R) (H : R → Bool) (hz : H zero=false)
    (sound : ∀ w, good w → E w=zero) (w : W) (hg : good w) :
    H (E w)=false := by rw [sound w hg,hz]

theorem affine_restrict_retains {W T S : Type} (lift : T → W) (f : T → Bool)
    (lift2 : S → T) (cover : ∀ t, f t=false → ∃ s, lift2 s=t)
    (w : W) (t : T) (h : lift t=w) (hf : f t=false) :
    ∃ s, lift (lift2 s)=w := by
  obtain ⟨s,hs⟩ := cover t hf
  exact ⟨s,by rw [hs,h]⟩

theorem too_many_bad {W : Type} (good : W → Bool) (xs : List W)
    (q : Nat) (hlen : xs.length > q)
    (bad : (xs.filter (fun x => !(good x))).length ≤ q) :
    ∃ x ∈ xs, good x=true := by
  classical
  by_cases h : ∃ x ∈ xs, good x=true
  · exact h
  · exfalso
    have allBad : ∀ x ∈ xs, Bool.not (good x) = true := by
      intro x hx
      cases hg : good x
      · rfl
      · exact False.elim (h ⟨x,hx,hg⟩)
    have eq : xs.filter (fun x => !(good x))=xs := List.filter_eq_self.mpr allBad
    rw [eq] at bad
    omega

theorem no_upgrade_if_retrieved {W : Type} (valid : W → Prop)
    (emitted : Option W) (found : W)
    (retrieve : emitted=some found) (good : valid found) :
    ∀ _later : W, ∃ w, emitted=some w ∧ valid w :=
  fun _ => ⟨found,retrieve,good⟩

#print axioms signed_cancel
#print axioms all_true_implies_zero
#print axioms signed_relaxation_retains
#print axioms affine_restrict_retains
#print axioms too_many_bad
#print axioms no_upgrade_if_retrieved
end A2325
