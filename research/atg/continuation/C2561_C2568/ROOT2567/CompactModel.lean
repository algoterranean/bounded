import Std
namespace Compact2567

/-- Clause family: each possible antecedent pattern has a single
allowed output. This is exactly the truth-table CNF interface. -/
def TruthCNF {a : Type} (f : a → Bool) (ins : a) (out : Bool) : Prop :=
  ∀ p, ins ≠ p ∨ out = f p

theorem truth_cnf_exact {a : Type} (f : a → Bool) (ins : a) (out : Bool) :
    TruthCNF f ins out ↔ out = f ins := by
  constructor
  · intro h
    rcases h ins with h | h
    · exact False.elim (h rfl)
    · exact h
  · intro h p
    by_cases he : ins = p
    · exact Or.inr (he ▸ h)
    · exact Or.inl he

/-- Actual finite deterministic local transition rule. No global
assignment witness is assumed by uniqueness. -/
theorem local_tableau_unique {Cell : Type} {Pat : Type}
    (pattern : (Cell → Bool) → Cell → Pat)
    (f : Pat → Bool) (T : Nat) (u v : Nat → Cell → Bool)
    (h0 : ∀ c, u 0 c = v 0 c)
    (hu : ∀ t, t<T → ∀ c, TruthCNF f (pattern (u t) c) (u (t+1) c))
    (hv : ∀ t, t<T → ∀ c, TruthCNF f (pattern (v t) c) (v (t+1) c)) :
    ∀ t, t≤T → ∀ c, u t c = v t c := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht c
    have ht' : t<T := by omega
    have row : u t = v t := funext (ih (by omega))
    rw [(truth_cnf_exact _ _ _).mp (hu t ht' c),
        (truth_cnf_exact _ _ _).mp (hv t ht' c), row]

/-- The output of every satisfying local tableau is the ordinary
deterministic output, separately for each marked input. -/
theorem terminal_projection {Input Cell Pat : Type}
    (pattern : (Cell → Bool) → Cell → Pat) (f : Pat → Bool)
    (T : Nat) (finalCell : Cell)
    (w actual : Input → Nat → Cell → Bool)
    (initial : ∀ x c, w x 0 c = actual x 0 c)
    (hw : ∀ x t, t<T → ∀ c, TruthCNF f (pattern (w x t) c) (w x (t+1) c))
    (ha : ∀ x t, t<T → ∀ c, TruthCNF f (pattern (actual x t) c) (actual x (t+1) c)) :
    ∀ x, w x T finalCell = actual x T finalCell := by
  intro x
  exact local_tableau_unique pattern f T (w x) (actual x) (initial x) (hw x) (ha x) T (Nat.le_refl T) finalCell

/-- Exact output-register composition obstruction: if any satisfying
witness is readable at paid cost and the projection is exact, then
the corresponding language is readable at a paid cost. The circuit
representation and hard bound are external hypotheses of this kernel. -/
theorem projection_obstruction {W I : Type}
    (sat compact : W → Prop) (hard : I → Bool)
    (read : W → I → Bool)
    (small : (I → Bool) → Prop)
    (compose : ∀ w, compact w → small (read w))
    (terminal : ∀ w, sat w → ∀ x, read w x = hard x)
    (noSmall : ¬ small hard) :
    ∀ w, sat w → ¬ compact w := by
  intro w hs hc
  have eq : read w = hard := funext (terminal w hs)
  exact noSmall (eq ▸ compose w hc)

/-- A single common finite index exponent covers a finite list of
compact bounds; this is the elementary numeric component only. -/
theorem finite_max_bound (xs : List Nat) : ∃ b, ∀ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max a b, ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hb _ h) (Nat.le_max_right _ _)

/-- Actual matching tuples, once represented, jointly defeat every
individual range-avoidance claim; no separate model is required. -/
theorem joint_range_omission {Y C X V : Type} (eligible : Nat → Y → Prop)
    (matchRow : Nat → Y → C → X → V → Prop)
    (supply : ∀ k y, eligible k y → ∃ c x v, matchRow k y c x v) :
    ∀ k, ¬ ∃ y, eligible k y ∧ ∀ c x v, ¬ matchRow k y c x v := by
  intro k h
  obtain ⟨y,hy,hn⟩ := h
  obtain ⟨c,x,v,hm⟩ := supply k y hy
  exact hn c x v hm

#print axioms truth_cnf_exact
#print axioms local_tableau_unique
#print axioms terminal_projection
#print axioms projection_obstruction
#print axioms finite_max_bound
#print axioms joint_range_omission
end Compact2567
