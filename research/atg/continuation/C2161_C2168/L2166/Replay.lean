import Std
namespace L2166Replay

-- On legal marked canonical raw; original Q factors into static/core
-- checks independent of submitted challenge, and the final local field.
def Q {Raw Witness Reply : Type}
    (Core : Raw → Reply → Prop) (yes : Reply → Bool)
    (assignment : Reply → Witness) (Val : Raw → Witness → Prop)
    (f : Raw) (w : Witness) (z : Reply) : Prop :=
  Core f z ∧ (if yes z then Val f (assignment z) else ¬ Val f w)

theorem reuse_yes {Raw Witness Reply : Type} (Core : Raw → Reply → Prop)
    (yes : Reply → Bool) (a : Reply → Witness) (Val : Raw → Witness → Prop)
    (f : Raw) (w w' : Witness) (z : Reply)
    (h : Q Core yes a Val f w z) (hy : yes z = true) :
    Q Core yes a Val f w' z := by simp_all [Q]

theorem reuse_no {Raw Witness Reply : Type} (Core : Raw → Reply → Prop)
    (yes : Reply → Bool) (a : Reply → Witness) (Val : Raw → Witness → Prop)
    (f : Raw) (w w' : Witness) (z : Reply)
    (h : Q Core yes a Val f w z) (hn : yes z = false) (hw : ¬ Val f w') :
    Q Core yes a Val f w' z := by simp_all [Q]

theorem repeat_upgrade {Raw Witness Reply : Type} (Core : Raw → Reply → Prop)
    (yes : Reply → Bool) (a : Reply → Witness) (Val : Raw → Witness → Prop)
    (unique_sign : ∀ f z z', Core f z → Core f z' → yes z = yes z')
    (f : Raw) (w w' : Witness) (z : Reply)
    (h : Q Core yes a Val f w z) (hn : yes z = false) (hw : Val f w') :
    ∀ z', ¬ Q Core yes a Val f w' z' := by
  intro z' h'
  have hsign : yes z' = false := (unique_sign f z' z h'.1 h.1).trans hn
  exact ((by simpa [Q,hsign] using h'.2) : ¬Val f w') hw

inductive Choice (Reply : Type) where
  | doneBad
  | reuse (z : Reply)
  | ask

abbrev Hist (Query Reply : Type) := List (Query × Reply)
abbrev Stage (Query Reply : Type) := Hist Query Reply → Query

def run {Query Reply : Type}
    (choose : Hist Query Reply → Query → Choice Reply)
    (teacher : Hist Query Reply → Query → Reply)
    (h : Hist Query Reply) : List (Stage Query Reply) → Option (Hist Query Reply)
  | [] => some h
  | W::Ws =>
    let q := W h
    match choose h q with
    | .doneBad => none
    | .reuse z => run choose teacher (h++[(q,z)]) Ws
    | .ask => run choose teacher (h++[(q,teacher h q)]) Ws

def Valid {Query Reply : Type} (localQ : Query → Reply → Prop)
    (h : Hist Query Reply) : Prop := ∀ p ∈ h, localQ p.1 p.2

theorem append_valid {Query Reply : Type} (localQ : Query → Reply → Prop)
    (h : Hist Query Reply) (q : Query) (z : Reply)
    (hh : Valid localQ h) (hz : localQ q z) :
    Valid localQ (h++[(q,z)]) := by
  intro p hp
  have he := List.mem_append.mp hp
  cases he with
  | inl hmem => exact hh p hmem
  | inr hmem =>
    have heq : p = (q,z) := List.mem_singleton.mp hmem
    subst p
    exact hz

theorem lift_complete {Query Reply : Type} (localQ : Query → Reply → Prop)
    (choose : Hist Query Reply → Query → Choice Reply)
    (teacher : Hist Query Reply → Query → Reply)
    (safeReuse : ∀ h q z, Valid localQ h → choose h q = .reuse z → localQ q z)
    (safeAsk : ∀ h q, Valid localQ h → choose h q = .ask → localQ q (teacher h q))
    (h : Hist Query Reply) (hh : Valid localQ h)
    (Ws : List (Stage Query Reply)) (out : Hist Query Reply)
    (hr : run choose teacher h Ws = some out) :
    Valid localQ out := by
  induction Ws generalizing h with
  | nil => simp [run] at hr; subst out; exact hh
  | cons W Ws ih =>
    cases hc : choose h (W h) with
    | doneBad => simp [run,hc] at hr
    | reuse z =>
      have hv := append_valid localQ h (W h) z hh (safeReuse h (W h) z hh hc)
      exact ih (h++[(W h,z)]) hv (by simpa [run,hc] using hr)
    | ask =>
      have hz := safeAsk h (W h) hh hc
      have hv := append_valid localQ h (W h) (teacher h (W h)) hh hz
      exact ih (h++[(W h,teacher h (W h))]) hv (by simpa [run,hc] using hr)

#print axioms reuse_yes
#print axioms reuse_no
#print axioms repeat_upgrade
#print axioms append_valid
#print axioms lift_complete
end L2166Replay
