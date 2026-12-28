import Std
namespace ROOT1695

theorem relative_negative {F W J C : Type}
    (Val : F → W → Prop) (Target : J → Prop)
    (Check : F → C → Prop)
    (sound : ∀ f c w, Check f c → Val f w → ∃ j, Target j)
    (avoid : ∀ j, ¬ Target j)
    (f : F) (c : C) (hc : Check f c) : ¬ ∃ w, Val f w := by
  rintro ⟨w,hw⟩
  obtain ⟨j,hj⟩ := sound f c w hc hw
  exact avoid j hj

theorem relative_complete {F W J C : Type}
    (Val : F → W → Prop) (Target : J → Prop)
    (Check : F → C → Prop)
    (sound : ∀ f c w, Check f c → Val f w → ∃ j, Target j)
    (avoid : ∀ j, ¬ Target j)
    (cover : ∀ f, (¬ ∃ w, Val f w) → ∃ c, Check f c)
    (f : F) : (¬ ∃ w, Val f w) ↔ ∃ c, Check f c := by
  constructor
  · exact cover f
  · rintro ⟨c,hc⟩
    exact relative_negative Val Target Check sound avoid f c hc

-- Finite external checker list: the same protected tag exclusion
-- rules out each indexed represented proof, regardless of checker reflection.
theorem tagged_omit {Proof : Type} (R : Nat → Proof → Prop)
    (k : Nat) (J : Nat → Proof → Prop)
    (tag : ∀ j p, j < k → R j p → J j p)
    (avoid : ∀ j p, ¬ J j p)
    (j : Nat) (hj : j < k) (p : Proof) : ¬ R j p := by
  intro hp
  exact avoid j p (tag j p hj hp)

theorem cut_witness_complete {F C H : Type} (N : F → Prop)
    (cert : F → C → Prop) (eval : F → C → H → Prop)
    (cover : ∀ f, N f → ∃ c, cert f c)
    (build : ∀ f c, cert f c → ∃ h, eval f c h)
    (proj : ∀ f c h, eval f c h → cert f c)
    (sound : ∀ f c, cert f c → N f)
    (boundC : C → Prop) (boundH : H → Prop)
    (hc : ∀ c, boundC c) (hh : ∀ h, boundH h)
    (f : F) :
    N f ↔ ∃ c h, boundC c ∧ boundH h ∧ eval f c h := by
  constructor
  · intro hN
    obtain ⟨c,hc'⟩ := cover f hN
    obtain ⟨h,he⟩ := build f c hc'
    exact ⟨c,h,hc c,hh h,he⟩
  · rintro ⟨c,h,_,_,he⟩
    exact sound f c (proj f c h he)

#print axioms relative_negative
#print axioms relative_complete
#print axioms tagged_omit
#print axioms cut_witness_complete
end ROOT1695
