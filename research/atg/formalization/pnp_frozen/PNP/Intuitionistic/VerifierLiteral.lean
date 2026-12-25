import PNP.Intuitionistic.VerifierState

/-! Elimination of the literal-update certificate's auxiliary witnesses. -/
namespace PNP.Intuitionistic.SATArithmetic

def LiteralTrue (mode a m j : Nat) : Prop :=
  (mode = 3 ∧ a / 2 ^ (m - j - 1) % 2 = 1) ∨ (mode = 4 ∧ a / 2 ^ (m - j - 1) % 2 = 0)

instance (mode a m j : Nat) : Decidable (LiteralTrue mode a m j) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

def nextSeen (j seen : Nat) : Nat := if j = seen then seen + 1 else seen
def nextClause (mode a m j c : Nat) : Nat := if c = 1 ∨ LiteralTrue mode a m j then 1 else 0

def LiteralResult (n m a mode j seen c all after : Nat) : Prop :=
  j < m ∧ m - j - 1 ≤ n + 8 ∧
  ∃ seen', seen' ≤ n + 8 ∧ ∃ c', c' ≤ n + 8 ∧
    ((j = seen ∧ seen' = seen + 1) ∨ (j < seen ∧ seen' = seen)) ∧
    (((c = 1 ∨ LiteralTrue mode a m j) ∧ c' = 1) ∨
      (c = 0 ∧ ¬ LiteralTrue mode a m j ∧ c' = 0)) ∧
    after = (ParserState.mk 0 0 seen' c' all 1).code n

theorem literal_certificate (n m a mode j seen c all after : Nat) :
    (∃ off, off ≤ n + 8 ∧ ∃ b, b ≤ n + 8 ∧ ∃ seen', seen' ≤ n + 8 ∧
      ∃ c', c' ≤ n + 8 ∧ off + j + 1 = m ∧ b = a / 2 ^ off % 2 ∧
      ((j = seen ∧ seen' = seen + 1) ∨ (j + 1 ≤ seen ∧ seen' = seen)) ∧
      (((c = 1 ∨ ((mode = 3 ∧ b = 1) ∨ (mode = 4 ∧ b = 0))) ∧ c' = 1) ∨
        (c = 0 ∧ ¬ ((mode = 3 ∧ b = 1) ∨ (mode = 4 ∧ b = 0)) ∧ c' = 0)) ∧
      after = (ParserState.mk 0 0 seen' c' all 1).code n) ↔
    LiteralResult n m a mode j seen c all after := by
  constructor
  · rintro ⟨off, ho, b, _, seen', hs, c', hc, he, rfl, hj, hcl, ha⟩
    have hoff : off = m - j - 1 := by omega
    subst off
    exact ⟨by omega, ho, seen', hs, c', hc, by simpa only [Nat.add_one_le_iff] using hj, hcl, ha⟩
  · rintro ⟨hj, ho, seen', hs, c', hc, hseen, hcl, ha⟩
    have hb := Nat.mod_lt (a / 2 ^ (m - j - 1)) (by decide : 0 < 2)
    exact ⟨m - j - 1, ho, a / 2 ^ (m - j - 1) % 2, by omega, seen', hs, c', hc,
      by omega, rfl, by simpa only [Nat.add_one_le_iff] using hseen, hcl, ha⟩

theorem literalUpdate_truth (n m a digit before after mode j seen c all : ATerm) (ρ : NEnv) :
    (literalUpdate n m a digit before after mode j seen c all).truth ρ ↔
      LiteralResult (n.eval ρ) (m.eval ρ) (a.eval ρ) (mode.eval ρ) (j.eval ρ)
        (seen.eval ρ) (c.eval ρ) (all.eval ρ) (after.eval ρ) := by
  let ts := (n + 8) :: [n, m, a, digit, before, after, mode, j, seen, c, all]
  have ht (t : ATerm) (h : t ∈ ts) (σ : NEnv) (v k : Nat) (hv : fresh ts ≤ v) :
      t.eval (σ.set v k) = t.eval σ := eval_set_ge_fresh h σ v k hv
  have hn := ht n (by simp [ts])
  have hm := ht m (by simp [ts])
  have ha := ht a (by simp [ts])
  have ho := ht after (by simp [ts])
  have hmode := ht mode (by simp [ts])
  have hj := ht j (by simp [ts])
  have hs := ht seen (by simp [ts])
  have hc := ht c (by simp [ts])
  have hall := ht all (by simp [ts])
  dsimp only [ts] at hn hm ha ho hmode hj hs hc hall
  simp only [literalUpdate, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.neg, Formula.bot, Formula.truth, Formula.lt,
    ands_cons_truth, ands_nil_truth, and_true, bit_truth, verifierRow_eval,
    ATerm.eval, NEnv.set_same, Nat.zero_ne_one, imp_false]
  simp (disch := omega) only [hn, hm, ha, ho, hmode, hj, hs, hc, hall, NEnv.set, if_neg]
  simp only [ite_true]
  exact literal_certificate _ _ _ _ _ _ _ _ _

theorem literalResult_eq (n m a mode j seen c all after : Nat)
    (hm : m ≤ n) (hj : j < m) (hjs : j ≤ seen) (hs : seen ≤ n) (hc : c ≤ 1) :
    LiteralResult n m a mode j seen c all after ↔
      after = (ParserState.mk 0 0 (nextSeen j seen) (nextClause mode a m j c) all 1).code n := by
  constructor
  · rintro ⟨_, _, seen', _, c', _, hseen, hcl, ha⟩
    have he : seen' = nextSeen j seen := by
      rcases hseen with ⟨rfl, rfl⟩ | ⟨hlt, rfl⟩
      · simp [nextSeen]
      · simp [nextSeen, show j ≠ seen' by omega]
    have hce : c' = nextClause mode a m j c := by
      rcases hcl with ⟨htrue, rfl⟩ | ⟨rfl, hfalse, rfl⟩
      · simp [nextClause, htrue]
      · simp [nextClause, hfalse]
    simpa only [he, hce] using ha
  · intro ha
    refine ⟨hj, by omega, nextSeen j seen, ?_, nextClause mode a m j c, ?_, ?_, ?_, ha⟩
    · unfold nextSeen; split <;> omega
    · unfold nextClause; split <;> omega
    · by_cases he : j = seen
      · exact Or.inl ⟨he, by simp [nextSeen, he]⟩
      · exact Or.inr ⟨by omega, by simp [nextSeen, he]⟩
    · by_cases ht : c = 1 ∨ LiteralTrue mode a m j
      · exact Or.inl ⟨ht, by simp [nextClause, ht]⟩
      · have hnot : ¬ LiteralTrue mode a m j := fun h => ht (Or.inr h)
        have hc0 : c = 0 := by have := fun h => ht (Or.inl h); omega
        exact Or.inr ⟨hc0, hnot, by simp [nextClause, ht]⟩

end PNP.Intuitionistic.SATArithmetic
