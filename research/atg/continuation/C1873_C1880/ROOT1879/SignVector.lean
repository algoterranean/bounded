import Std
namespace SignVector

/-- Actual scan of a represented status word. The index is relative to prev. -/
def edge : Bool → List Bool → Option Nat
  | _, [] => none
  | prev, b::bs => if prev && !b then some 0 else (edge b bs).map Nat.succ

/-- Last status, or the starting status for an empty suffix. -/
def finish : Bool → List Bool → Bool
  | b, [] => b
  | _, b::bs => finish b bs

theorem edge_exists (a : Bool) (bs : List Bool) (ha : a = true)
    (hb : finish a bs = false) : ∃ i, edge a bs = some i := by
  induction bs generalizing a with
  | nil => simp [finish,ha] at hb
  | cons b bs ih =>
    subst a
    cases b with
    | false => exact ⟨0,by simp [edge]⟩
    | true =>
      obtain ⟨i,hi⟩ := ih true rfl (by simpa [finish] using hb)
      exact ⟨i+1,by simp [edge,hi,Nat.succ_eq_add_one]⟩

theorem edge_sound (a : Bool) (bs : List Bool) (i : Nat)
    (h : edge a bs = some i) :
    (a::bs)[i]? = some true ∧ (a::bs)[i+1]? = some false := by
  induction bs generalizing a i with
  | nil => simp [edge] at h
  | cons b bs ih =>
    cases a <;> cases b <;> simp [edge] at h
    case true.false =>
      subst i
      simp
    all_goals
      obtain ⟨j,he,rfl⟩ := h
      have hh := ih _ j he
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hh

/-- A genuine represented bit readout cannot hide a violated implication at
    the adjacent transition found by the scan. -/
theorem no_hidden_induction_transition {A : Type} (val : Nat → A)
    (P : A → Prop) (bits : Nat → Bool) (n : Nat)
    (sound : ∀ j, j ≤ n → (bits j = true ↔ P (val j)))
    (step : ∀ j, j < n → P (val j) → P (val (j+1))) :
    bits 0 = true → bits n = true := by
  intro h
  induction n with
  | zero => exact h
  | succ n ih =>
    have hn := ih (fun j hj => sound j (Nat.le_trans hj (Nat.le_succ n)))
       (fun j hj => step j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    exact (sound (n+1) (by omega)).mpr
      (step n (by omega) ((sound n (by omega)).mp hn))

/-- Inclusion-maximal genuinely witnessed subset must contain every true bit:
    the extension operation needs only one omitted genuine witness. -/
theorem maximal_witnessed_subset (Included TrueStatus : Nat → Prop)
    (sound : ∀ i, Included i → TrueStatus i)
    (maximal : ∀ i, ¬Included i → TrueStatus i → False) :
    ∀ i, Included i ↔ TrueStatus i := by
  intro i
  constructor
  · exact sound i
  · intro h
    classical
    exact Classical.byContradiction (fun hn => maximal i hn h)

#print axioms edge_exists
#print axioms edge_sound
#print axioms no_hidden_induction_transition
#print axioms maximal_witnessed_subset
end SignVector
