import Std
namespace L2405

def subset {A : Type} (C P : A → Prop) : Prop := ∀ a,C a→P a

theorem collapse_equivalence {A : Type} (C P NP : A → Prop)
    (hCP : subset C P) (hPN : subset P NP) :
    NP=C ↔ (NP=P ∧ P=C) := by
  constructor
  · intro h
    have hPC : subset P C := by
      intro a ha
      have hh:=hPN a ha
      simpa [h] using hh
    have he : P=C := by
      funext a
      exact propext ⟨hPC a,hCP a⟩
    exact ⟨h.trans he.symm,he⟩
  · rintro ⟨h1,h2⟩
    exact h1.trans h2

theorem exact_nonproof {A : Type} (C P NP : A→Prop) (ProofD : Prop)
    (hCP : subset C P) (hPN : subset P NP)
    (hstd : NP≠P→¬ProofD)
    (havoid : P≠C→¬ProofD)
    (hprov : NP=C→ProofD) :
    ¬ProofD ↔ NP≠C := by
  constructor
  · intro h hc; exact h (hprov hc)
  · intro h
    by_cases hp : NP=P
    · have hc : P≠C := fun hc=>h ((collapse_equivalence C P NP hCP hPN).mpr ⟨hp,hc⟩)
      exact havoid hc
    · exact hstd hp

theorem pcm_classification {A : Type} (C P NP : A→Prop)
    (ProofD ProofNotD PCM : Prop) (hCP : subset C P) (hPN : subset P NP)
    (hstd : NP≠P→¬ProofD) (havoid : P≠C→¬ProofD)
    (hprov : NP=C→ProofD) (hpcm : PCM→¬ProofNotD) (hp : PCM) :
    (¬ProofD ∧ ¬ProofNotD) ↔ NP≠C := by
  rw [← exact_nonproof C P NP ProofD hCP hPN hstd havoid hprov]
  exact ⟨And.left,fun h=>⟨h,hpcm hp⟩⟩

theorem pcm_only_barrier {A : Type} (C P NP : A→Prop)
    (ProofD ProofNotD PCM : Prop) (hCP : subset C P) (hPN : subset P NP)
    (hprov : NP=C→ProofD)
    (hpcollapse : NP=P→PCM)
    (claim : PCM→¬ProofD∧¬ProofNotD) : NP≠C := by
  intro hc
  have hp := (collapse_equivalence C P NP hCP hPN).mp hc
  exact (claim (hpcollapse hp.1)).1 (hprov hc)

theorem selected_output {X Y : Type} (xs : X) (candidates : List Y)
    (valid : X→Y→Bool) (answer : Y→Bool) (target : X→Bool)
    (h : ∀ y,valid xs y=true→answer y=target xs)
    (found : (candidates.find? (valid xs)).isSome) :
    ∃ y,candidates.find? (valid xs)=some y ∧ answer y=target xs := by
  cases he : candidates.find? (valid xs) with
  | none => simp [he] at found
  | some y =>
    have hv := List.find?_some he
    exact ⟨y,rfl,h y hv⟩

theorem provable_total_graph_bridge {F T R W : Type}
    (delta : F→T→R→W→Prop) (Term : F→T→R→Prop)
    (Yes : R→Prop) (Val : F→W→Prop)
    (total : ∀ f,∃ t r a,delta f t r a)
    (term : ∀ f t r a,delta f t r a→Term f t r)
    (hy : ∀ f t r a,delta f t r a→Yes r→Val f a)
    (hn : ∀ f t r a,delta f t r a→¬Yes r→∀ w,¬Val f w) :
    ∀ f,∃ t r,Term f t r ∧ (Yes r ↔ ∃ w,Val f w) := by
  intro f
  obtain ⟨t,r,a,hd⟩:=total f
  refine ⟨t,r,term f t r a hd,?_,?_⟩
  · intro h; exact ⟨a,hy f t r a hd h⟩
  · rintro ⟨w,hw⟩
    classical
    by_cases hh : Yes r
    · exact hh
    · exact False.elim (hn f t r a hd hh w hw)

#print axioms collapse_equivalence
#print axioms exact_nonproof
#print axioms pcm_classification
#print axioms pcm_only_barrier
#print axioms selected_output
#print axioms provable_total_graph_bridge
end L2405
