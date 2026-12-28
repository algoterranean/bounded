import Std
namespace Z1587

theorem observedReplay {A S Q : Type} (summary : A → S)
    (actual : A → Q) (projected : S → Q)
    (h : ∀ a, actual a=projected (summary a)) (a : A) (s : S)
    (hs : summary a=s) : actual a=projected s := by rw [h,hs]

theorem commonWitnessSummary {A B S : Type} (lambda : A → S)
    (valid : A → Prop) (validB : B → Prop)
    (lift : A → B) (obs : B → S)
    (hvalid : ∀ a, valid a → validB (lift a))
    (hobs : ∀ a, valid a → obs (lift a)=lambda a)
    (a : A) (ha : valid a) : ∃ b, validB b ∧ obs b=lambda a :=
  ⟨lift a,hvalid a ha,hobs a ha⟩

theorem freshFinal (valid : Bool) :
    (if valid then valid else !valid) = true := by cases valid <;> rfl

theorem affineMask (a b c target : Int) (h : b=target-a-c) :
    a+b+c=target := by omega

theorem repeatedNo (existsWitness : Prop) (submittedValid : Prop)
    (h : submittedValid → existsWitness) (hn : ¬existsWitness) :
    ¬submittedValid := fun hv => hn (h hv)

#print axioms observedReplay
#print axioms commonWitnessSummary
#print axioms freshFinal
#print axioms affineMask
#print axioms repeatedNo
end Z1587
