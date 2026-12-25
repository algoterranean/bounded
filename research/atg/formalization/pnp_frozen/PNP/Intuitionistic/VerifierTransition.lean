import PNP.Intuitionistic.VerifierLiteral

/-! Executable parser transitions and the exact interpretation of verifierStep. -/
namespace PNP.Intuitionistic.SATArithmetic

def literalState (m a : Nat) (s : ParserState) : ParserState :=
  ⟨0, 0, nextSeen s.index s.seen, nextClause s.mode a m s.index s.clauseOK, s.allOK, 1⟩

/-- Reads one bit. Mode 5, malformed tags, and invalid variable references
have no successor. State-size restrictions belong to ParserStep. -/
def parserNext (m a digit : Nat) (s : ParserState) : Option ParserState :=
  match s.mode, digit with
  | 0, 0 => some ⟨1, s.index, s.seen, s.clauseOK, s.allOK, s.openClause⟩
  | 0, 1 => some ⟨2, s.index, s.seen, s.clauseOK, s.allOK, s.openClause⟩
  | 1, 0 => some ⟨0, 0, s.seen, 0, s.allOK * s.clauseOK, 0⟩
  | 1, 1 => some ⟨3, 0, s.seen, s.clauseOK, s.allOK, 1⟩
  | 2, 0 => some ⟨4, 0, s.seen, s.clauseOK, s.allOK, 1⟩
  | 2, 1 => if s.openClause = 0 then some ⟨5, 0, s.seen, s.clauseOK, s.allOK, 0⟩ else none
  | 3, 1 | 4, 1 => some ⟨s.mode, s.index + 1, s.seen, s.clauseOK, s.allOK, 1⟩
  | 3, 0 | 4, 0 =>
      if s.index ≤ s.seen ∧ s.index < m then some (literalState m a s) else none
  | _, _ => none

private def ActionCases (n m digit : Nat) (s : ParserState) (after : Nat) (literal : Prop) : Prop :=
  (s.mode = 0 ∧ digit = 0 ∧ after = (ParserState.mk 1 s.index s.seen s.clauseOK s.allOK s.openClause).code n) ∨
  (s.mode = 0 ∧ digit = 1 ∧ after = (ParserState.mk 2 s.index s.seen s.clauseOK s.allOK s.openClause).code n) ∨
  (s.mode = 1 ∧ digit = 0 ∧ after = (ParserState.mk 0 0 s.seen 0 (s.allOK * s.clauseOK) 0).code n) ∨
  (s.mode = 1 ∧ digit = 1 ∧ after = (ParserState.mk 3 0 s.seen s.clauseOK s.allOK 1).code n) ∨
  (s.mode = 2 ∧ digit = 0 ∧ after = (ParserState.mk 4 0 s.seen s.clauseOK s.allOK 1).code n) ∨
  (s.mode = 2 ∧ digit = 1 ∧ s.openClause = 0 ∧ after = (ParserState.mk 5 0 s.seen s.clauseOK s.allOK 0).code n) ∨
  ((s.mode = 3 ∨ s.mode = 4) ∧ digit = 1 ∧
    after = (ParserState.mk s.mode (s.index + 1) s.seen s.clauseOK s.allOK 1).code n) ∨
  ((s.mode = 3 ∨ s.mode = 4) ∧ digit = 0 ∧ s.index ≤ s.seen ∧ s.index < m ∧ literal)

private theorem actionCases_literal (n m a digit : Nat) (s : ParserState) (after : Nat)
    (hm : m ≤ n) (hs : s.Valid n) :
    ActionCases n m digit s after
      (LiteralResult n m a s.mode s.index s.seen s.clauseOK s.allOK after) ↔
    ActionCases n m digit s after (after = (literalState m a s).code n) := by
  have hc : (s.index ≤ s.seen ∧ s.index < m ∧
      LiteralResult n m a s.mode s.index s.seen s.clauseOK s.allOK after) ↔
      (s.index ≤ s.seen ∧ s.index < m ∧ after = (literalState m a s).code n) := by
    by_cases hj : s.index < m <;> by_cases hjs : s.index ≤ s.seen
    · simp only [hj, hjs, true_and, literalState,
        literalResult_eq n m a s.mode s.index s.seen s.clauseOK s.allOK after
          hm hj hjs hs.2.2.1 hs.2.2.2.1]
    all_goals simp [hj, hjs]
  simp only [ActionCases, hc]

private theorem actionCases_next (n m a digit : Nat) (s : ParserState) (after : Nat)
    (hs : s.Valid n) (hd : digit ≤ 1) :
    ActionCases n m digit s after (after = (literalState m a s).code n) ↔
      (parserNext m a digit s).map (ParserState.code n) = some after := by
  obtain ⟨mode, j, seen, c, all, o⟩ := s
  have hm : mode ≤ 5 := hs.1
  have modes : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4 ∨ mode = 5 := by omega
  have digits : digit = 0 ∨ digit = 1 := by omega
  rcases modes with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases digits with rfl | rfl <;>
    simp only [ActionCases, parserNext, Option.map_some, Option.some.injEq,
      Option.map_none, reduceCtorEq, Nat.reduceEqDiff, true_and, false_and, or_false,
      false_or, and_self]
  all_goals first | exact eq_comm | (split <;> simp_all [eq_comm])
  all_goals omega

def ParserStep (n m a digit before after : Nat) : Prop :=
  ∃ s : ParserState, s.Valid n ∧ before = s.code n ∧ digit ≤ 1 ∧
    (parserNext m a digit s).map (ParserState.code n) = some after

private def StepCertificate (n m a digit before after : Nat) : Prop :=
  ∃ mode, mode ≤ n + 8 ∧ ∃ j, j ≤ n + 8 ∧ ∃ seen, seen ≤ n + 8 ∧
    ∃ c, c ≤ n + 8 ∧ ∃ all, all ≤ n + 8 ∧ ∃ o, o ≤ n + 8 ∧
    ((ParserState.mk mode j seen c all o).Valid n ∧
      before = (ParserState.mk mode j seen c all o).code n) ∧ digit ≤ 1 ∧
    ActionCases n m digit ⟨mode, j, seen, c, all, o⟩ after
      (LiteralResult n m a mode j seen c all after)

private theorem step_certificate (n m a digit before after : Nat) (hm : m ≤ n) :
    StepCertificate n m a digit before after ↔ ParserStep n m a digit before after := by
  constructor
  · rintro ⟨mode, _, j, _, seen, _, c, _, all, _, o, _, ⟨hs, he⟩, hd, ha⟩
    refine ⟨⟨mode, j, seen, c, all, o⟩, hs, he, hd, ?_⟩
    exact (actionCases_next _ _ _ _ _ _ hs hd).mp
      ((actionCases_literal _ _ _ _ _ _ hm hs).mp ha)
  · rintro ⟨s, hs, he, hd, ha⟩
    have ⟨h0, h1, h2, h3, h4, h5⟩ := hs
    refine ⟨s.mode, by omega, s.index, by omega, s.seen, by omega,
      s.clauseOK, by omega, s.allOK, by omega, s.openClause, by omega, ⟨hs, he⟩, hd, ?_⟩
    exact (actionCases_literal _ _ _ _ _ _ hm hs).mpr
      ((actionCases_next _ _ _ _ _ _ hs hd).mpr ha)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem verifierStep_truth (n m a digit before after : ATerm) (ρ : NEnv)
    (hm : m.eval ρ ≤ n.eval ρ) :
    (verifierStep n m a digit before after).truth ρ ↔
      ParserStep (n.eval ρ) (m.eval ρ) (a.eval ρ) (digit.eval ρ) (before.eval ρ) (after.eval ρ) := by
  let ts := (n + 8) :: [n, m, a, digit, before, after]
  have ht (t : ATerm) (h : t ∈ ts) (σ : NEnv) (v k : Nat) (hv : fresh ts ≤ v) :
      t.eval (σ.set v k) = t.eval σ := eval_set_ge_fresh h σ v k hv
  have hn := ht n (by simp [ts])
  have hm' := ht m (by simp [ts])
  have ha := ht a (by simp [ts])
  have hd := ht digit (by simp [ts])
  have hb := ht before (by simp [ts])
  have ho := ht after (by simp [ts])
  dsimp only [ts] at hn hm' ha hd hb ho
  simp only [verifierStep, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, Formula.lt, verifierRowGraph_truth, ors,
    literalUpdate_truth, verifierRow_eval, Formula.bot, Nat.zero_ne_one, or_false,
    ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hn, hm', ha, hd, hb, ho, NEnv.set, if_neg]
  simp only [ite_true, Nat.add_one_le_iff]
  exact step_certificate _ _ _ _ _ _ hm

theorem ParserStep.deterministic {n m a digit before x y : Nat}
    (hx : ParserStep n m a digit before x) (hy : ParserStep n m a digit before y) : x = y := by
  obtain ⟨s, hs, hb, _, hx⟩ := hx
  obtain ⟨t, ht, hb', _, hy⟩ := hy
  have he := ParserState.code_inj hs ht (hb.symm.trans hb')
  subst t
  exact Option.some.inj (hx.symm.trans hy)

end PNP.Intuitionistic.SATArithmetic
