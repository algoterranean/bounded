import Std
namespace Cycle1144
inductive Strategy (C X : Type) : Nat → Type where
  | stop : Strategy C X 0
  | next {n : Nat} : C → (X → Strategy C X n) → Strategy C X (n+1)

def wins {C X : Type} (R : C → X → Prop) {n : Nat} : Strategy C X n → Prop
  | .stop => False
  | .next c cont => ∀ x, R c x ∨ wins R (cont x)

def supported {C X : Type} (S : C → Prop) {n : Nat} : Strategy C X n → Prop
  | .stop => True
  | .next c cont => S c ∧ ∀ x, supported S (cont x)

theorem winning_supported_has_correct {C X : Type} (R : C → X → Prop) (S : C → Prop)
    {n : Nat} (t : Strategy C X n) :
    wins R t → supported S t → ∃ c, S c ∧ ∀ x, R c x := by
  classical
  induction t with
  | stop => simp [wins]
  | next c cont ih =>
    intro hw hs
    change (∀ x, R c x ∨ wins R (cont x)) at hw
    change S c ∧ (∀ x, supported S (cont x)) at hs
    by_cases hc : ∀ x, R c x
    · exact ⟨c, hs.1, hc⟩
    · obtain ⟨x, hx⟩ := Classical.not_forall.mp hc
      exact ih x ((hw x).resolve_left hx) (hs.2 x)

theorem list_support_cover {C X : Type} (R : C → X → Prop) (L : List C)
    {n : Nat} (t : Strategy C X n)
    (h : wins R t) (hs : supported (fun c => c ∈ L) t) :
    ∃ c ∈ L, ∀ x, R c x := winning_supported_has_correct R _ t h hs

theorem two_round_cover {C X : Type} (R : C → X → Prop)
    (L : List C) (c : C) (d : X → C)
    (hc : c ∈ L) (hd : ∀ x, d x ∈ L)
    (hw : ∀ x y, R c x ∨ R (d x) y) :
    ∃ c ∈ L, ∀ x, R c x := by
  classical
  by_cases h : ∀ x, R c x
  · exact ⟨c, hc, h⟩
  · obtain ⟨x, hx⟩ := Classical.not_forall.mp h
    exact ⟨d x, hd x, fun y => (hw x y).resolve_left hx⟩

theorem proposal_list_sound_complete {C F W : Type} (L : F → List C)
    (out : C → F → W) (V : F → W → Prop)
    (h : ∀ f, (∃ w, V f w) → ∃ c ∈ L f, V f (out c f)) :
    ∀ f, (∃ c ∈ L f, V f (out c f)) ↔ ∃ w, V f w := by
  intro f
  constructor
  · rintro ⟨c, _, hw⟩
    exact ⟨out c f, hw⟩
  · exact h f

theorem global_candidate_enough {C X F W : Type} (R : C → X → Prop)
    (L : List C) {n : Nat} (t : Strategy C X n)
    (hw : wins R t) (hs : supported (fun c => c ∈ L) t)
    (V : F → W → Prop) (out : C → F → W)
    (correct : ∀ c, (∀ x, R c x) → ∀ f, (∃ w, V f w) → V f (out c f)) :
    ∀ f, (∃ c ∈ L, V f (out c f)) ↔ ∃ w, V f w := by
  obtain ⟨c, hc, hr⟩ := list_support_cover R L t hw hs
  exact proposal_list_sound_complete (fun _ => L) out V
    (fun f hf => ⟨c, hc, correct c hr f hf⟩)

theorem pointwise_cover_not_global :
    (∀ x : Bool, ∃ c : Bool, c = x) ∧ ¬ ∃ c : Bool, ∀ x : Bool, c = x := by
  constructor
  · intro x; exact ⟨x, rfl⟩
  · rintro ⟨c,hc⟩
    cases c
    · have h := hc true; contradiction
    · have h := hc false; contradiction

theorem bounded_portfolio_cover {C X Z : Type} (R : C → X → Prop)
    {n : Nat} (t : Strategy C X n)
    (hw : wins R t) (encode : C → Z) (decode : Z → C)
    (Zs : List Z)
    (h : supported (fun c => encode c ∈ Zs ∧ decode (encode c) = c) t)
    : ∃ c ∈ Zs.map decode, ∀ x, R c x := by
  obtain ⟨c, hc, hr⟩ := winning_supported_has_correct R _ t hw h
  refine ⟨c, ?_, hr⟩
  exact List.mem_map.mpr ⟨encode c, hc.1, hc.2⟩

#print axioms winning_supported_has_correct
#print axioms list_support_cover
#print axioms two_round_cover
#print axioms proposal_list_sound_complete
#print axioms global_candidate_enough
#print axioms pointwise_cover_not_global
#print axioms bounded_portfolio_cover
end Cycle1144
