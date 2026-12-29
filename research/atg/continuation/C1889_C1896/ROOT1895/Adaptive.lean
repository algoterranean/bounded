import Std
namespace Adaptive

theorem sign_unique (Pos Neg : Prop) (safe : Pos → Neg → False)
    (a b : Bool) (ha : if a then Pos else Neg)
    (hb : if b then Pos else Neg) : a = b := by
  cases a <;> cases b <;> simp_all

theorem transition_unique {S B : Type} (next : S → B → S)
    {a a' : S} {b b' : B} (hs : a = a') (hb : b = b') :
    next a b = next a' b' := by rw [hs,hb]

theorem same_sign_step {S : Type} (next : S → Bool → S)
    (Pos Neg : Prop) (safe : Pos → Neg → False)
    (a : S) (b c : Bool)
    (hb : if b then Pos else Neg) (hc : if c then Pos else Neg) :
    next a b = next a c := by
  rw [sign_unique Pos Neg safe b c hb hc]

theorem min_from_unique {A : Type} (Valid : A → Prop) (Lt : A → A → Prop)
    (w : A) (hw : Valid w) (unique : ∀ z, Valid z → z = w)
    (irrefl : ¬ Lt w w) : Valid w ∧ ¬ ∃ z, Valid z ∧ Lt z w := by
  refine ⟨hw, ?_⟩
  intro h; obtain ⟨z,hz,hl⟩ := h
  exact irrefl (unique z hz ▸ hl)

theorem finite_play_step {Q R : Type} (Good : Q → R → Prop)
    (Admitted : Q → Prop) (cover : ∀ q, Admitted q → ∃ r, Good q r)
    (next : List R → Q) (old : List R) (h : Admitted (next old)) :
    ∃ r, Good (next old) r ∧ ∃ extended : List R, extended = old ++ [r] := by
  obtain ⟨r,hr⟩ := cover _ h
  exact ⟨r,hr,old++[r],rfl⟩

#print axioms sign_unique
#print axioms transition_unique
#print axioms same_sign_step
#print axioms min_from_unique
#print axioms finite_play_step
end Adaptive
