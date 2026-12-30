import Std
namespace CycleZ1627
theorem joint_transport {W C : Type} (A : W → Prop) (Pass : C → Prop)
    (L : W → C) (sectionProof : ∀ w, A w → Pass (L w))
    (refute : ∀ c, ¬ Pass c) : ∀ w, ¬ A w :=
  fun w hw => refute (L w) (sectionProof w hw)
theorem opaque_coherence {A B : Type} (a b : A) (x y : B)
    (coherent : a=b → x=y) (h : a=b) : x=y := coherent h
theorem same_function_congruence {A B C : Type} (f : A → B → C)
    (a a' : A) (b b' : B) (ha : a=a') (hb : b=b') : f a b=f a' b' := by
  rw [ha,hb]
theorem critical_not_forced (old new : Prop) (sep : ¬old) (collapse : new → old) :
    ¬ new := fun hn => sep (collapse hn)
theorem bounded_joint_failure (P Q R : Prop) (h : (P ∧ Q) → R)
    (hn : ¬R) (hp : P) : ¬Q := fun hq => hn (h ⟨hp,hq⟩)
theorem duplicate_padding (P Q : Prop) (proof : ¬P) : ¬(P ∧ Q) := fun h => proof h.1
#print axioms joint_transport
#print axioms opaque_coherence
#print axioms same_function_congruence
#print axioms critical_not_forced
#print axioms bounded_joint_failure
#print axioms duplicate_padding
end CycleZ1627
