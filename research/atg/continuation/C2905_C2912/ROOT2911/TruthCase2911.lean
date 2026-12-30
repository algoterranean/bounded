import Std
namespace ATG.TruthCase2911

-- Same logical shape as L1668.Total, actual terminal predicates supplied.
def D {E K F R W : Type} (legal : E → K → Prop) (marked : F → Prop)
    (Y N : E → K → F → R → Prop) (Val : F → W → Prop) : Prop :=
  ∃ e k, legal e k ∧ ∀ f, marked f → ∃ r,
    (Y e k f r ∧ ∃ w, Val f w) ∨ (N e k f r ∧ ∀ w, ¬ Val f w)

-- Fixed program with total explicit record producer, witness producer,
-- and universally safe NO. These are the true open hypotheses used
-- by the P=NP implication over U (not assumed provable in bare PV).
theorem signedSelector {E K F R W : Type} (legal : E → K → Prop)
    (marked : F → Prop) (Y N : E → K → F → R → Prop)
    (Val : F → W → Prop) (e : E) (k : K) (out : F → Bool)
    (rec : F → R) (wit : F → W) (hl : legal e k)
    (hyes : ∀ f, marked f → out f=true → Y e k f (rec f) ∧ Val f (wit f))
    (hno : ∀ f, marked f → out f=false → N e k f (rec f))
    (hsafe : ∀ f w, marked f → Val f w → out f=true) :
    D legal marked Y N Val := by
  refine ⟨e,k,hl,?_⟩
  intro f hm
  refine ⟨rec f,?_⟩
  cases h : out f with
  | false =>
    refine Or.inr ⟨hno f hm h,?_⟩
    intro w hw
    have h' := hsafe f w hm hw
    rw [h] at h'
    contradiction
  | true =>
    have h' := hyes f hm h
    exact Or.inl ⟨h'.1,wit f,h'.2⟩

-- Converse semantic obstruction for a particular externally pinned
-- implementation, even if another solver is allowed by D.
theorem fixedRefute {F R W : Type} (marked : F → Prop)
    (Y N : F → R → Prop) (Val : F → W → Prop)
    (f : F) (hm : marked f)
    (bad : ∀ r, (¬Y f r ∨ ∀ w, ¬Val f w) ∧
                 (¬N f r ∨ ∃ w, Val f w)) :
    ¬ (∀ f, marked f → ∃ r,
         (Y f r ∧ ∃w, Val f w) ∨ (N f r ∧ ∀w, ¬Val f w)) := by
  intro h
  obtain ⟨r,hr⟩ := h f hm
  rcases hr with ⟨hy,w,hw⟩ | ⟨hn,hnv⟩
  · rcases (bad r).1 with hY|hV
    · exact hY hy
    · exact hV w hw
  · rcases (bad r).2 with hN|⟨w,hw⟩
    · exact hN hn
    · exact hnv w hw

#print axioms signedSelector
#print axioms fixedRefute
end ATG.TruthCase2911
