import Selection3591
namespace ROOT3607
open ROOT3591
/-- Unlike best_correct, this theorem requires only one honest transcript
in the roster. No assumption that each feasible prefix has an honest
continuation also present in the roster. -/
theorem best_roster_honest (roster : Ans n → Prop)
    (q : Ans n → Fin n → Bool)
    (x y : Ans n) (hx : best roster x) (hy : roster y)
    (htrue : ∀ i, y i = q y i)
    (hdep : ∀ u v i, samePrefix u v i → q u i = q v i)
    (hsound : ∀ u, roster u → ∀ i, u i=true → q u i=true) : x=y := by
  funext i
  have H : ∀ k : Nat, ∀ j : Fin n, j.val=k → x j=y j := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      have hp : samePrefix x y j := by
        intro l hl
        exact ih l.val (by omega) l rfl
      cases hxj : x j <;> cases hyj : y j
      · rfl
      · exact False.elim (hx.2 y hy j ⟨hp,hxj,hyj⟩)
      · have ht := hsound x hx.1 j hxj
        have hh := (hdep x y j hp).symm.trans ht
        have hc := (htrue j).trans hh
        simp [hyj] at hc
      · rfl
  exact H i.val i rfl

/-- An arbitrary incorrect candidate's first divergence from an honest
transcript is a falsely negative answer, not an undetected false YES. -/
theorem divergence_false_no (q : Ans n → Fin n → Bool)
    (x y : Ans n) (i : Fin n) (hp : samePrefix x y i)
    (hdiff : x i ≠ y i)
    (hdep : ∀ u v i, samePrefix u v i → q u i = q v i)
    (hsound : x i=true → q x i=true)
    (htrue : y i=q y i) : x i=false ∧ y i=true := by
  cases hx : x i <;> cases hy : y i <;> simp_all
  have h := hdep x y i hp
  simp_all

#print axioms best_roster_honest
#print axioms divergence_false_no
end ROOT3607
