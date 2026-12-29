import Std
namespace ROOT2127

inductive Valid {R Q : Type} (w : List R → Q) (ok : Q → R → Prop) : List R → Prop
  | nil : Valid w ok []
  | snoc {rs z} : Valid w ok rs → ok (w rs) z → Valid w ok (rs ++ [z])

theorem forward_valid {R Q : Type} {w w' : List R → Q} {ok : Q → R → Prop}
    (eq : ∀ rs, Valid w ok rs → w' rs = w rs) {rs} (h : Valid w ok rs) :
    Valid w' ok rs := by
  induction h with
  | nil => exact Valid.nil
  | snoc hp hq ih =>
    apply Valid.snoc ih
    rw [eq _ hp]
    exact hq

theorem backward_valid {R Q : Type} {w w' : List R → Q} {ok : Q → R → Prop}
    (eq : ∀ rs, Valid w ok rs → w' rs = w rs) {rs} (h : Valid w' ok rs) :
    Valid w ok rs := by
  induction h with
  | nil => exact Valid.nil
  | snoc hp hq ih =>
    apply Valid.snoc ih
    rw [←eq _ ih]
    exact hq

theorem passing_iff {R Q : Type} {w w' : List R → Q} {ok : Q → R → Prop}
    (eq : ∀ rs, Valid w ok rs → w' rs = w rs) (rs : List R) :
    Valid w ok rs ↔ Valid w' ok rs :=
  ⟨forward_valid eq, backward_valid eq⟩

theorem win_iff {R Q : Type} {w w' : List R → Q} {ok : Q → R → Prop}
    (eq : ∀ rs, Valid w ok rs → w' rs = w rs) (r : Nat) :
    (¬∃ rs, rs.length=r ∧ Valid w ok rs) ↔
    (¬∃ rs, rs.length=r ∧ Valid w' ok rs) := by
  constructor
  · intro h ⟨rs,hr,hv⟩; exact h ⟨rs,hr,backward_valid eq hv⟩
  · intro h ⟨rs,hr,hv⟩; exact h ⟨rs,hr,forward_valid eq hv⟩

theorem guarded_redact {A : Type} (flag : Bool) (pub priv : A)
    (h : flag=true) : (if flag then pub else priv) = pub := by simp [h]

theorem conditional_congruence {A B : Type} (valid : Prop) (a b : A)
    (f : A → B) (h : valid → a=b) : valid → f a=f b := by
  intro hv; exact congrArg f (h hv)

theorem local_trace_barrier {S : Type} (truth : S → Bool) (ok : S → Bool → Prop)
    (bad : S → Bool → Prop)
    (complete : ∀ s, ok s (truth s))
    (sound : ∀ s b, ok s b → truth s=b)
    (detect : ∀ s b, bad s b ↔ ¬ok s b) :
    ∀ s b, bad s b ↔ truth s ≠ b := by
  intro s b
  constructor
  · intro hb he
    have ho := complete s
    rw [he] at ho
    exact (detect s b).mp hb ho
  · intro hn
    apply (detect s b).mpr
    intro ho
    exact hn (sound s b ho)

theorem wrong_zero_predicts_true {S : Type} (truth : S → Bool)
    (bad : S → Bool → Prop) (h : ∀ s b, bad s b ↔ truth s ≠ b) :
    ∀ s, bad s false ↔ truth s=true := by
  intro s
  rw [h]
  cases truth s <;> simp

theorem one_sided_region_mass (n pairOne eps : Nat)
    (inside : pairOne = n ∨ pairOne = 0)
    (lo : n ≤ 2*pairOne + 2*eps)
    (hi : 2*pairOne ≤ n + 2*eps) : n ≤ 2*eps := by
  rcases inside with h | h <;> omega

#print axioms one_sided_region_mass
#print axioms forward_valid
#print axioms backward_valid
#print axioms passing_iff
#print axioms win_iff
#print axioms guarded_redact
#print axioms conditional_congruence
#print axioms local_trace_barrier
#print axioms wrong_zero_predicts_true
end ROOT2127
