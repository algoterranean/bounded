import PNP.Intuitionistic.MachineTable

/-! Initialization and one-step semantics of the frozen three-symbol
machine coding. All bridges refer to the actual arithmetic formulas. -/
namespace PNP.Intuitionistic.SATArithmetic

def StartState (e q : Nat) : Prop :=
  (∃ m t, Header e m q t ∧ ValidMachine e) ∨ (¬ ValidMachine e ∧ q = 2)

def Initial (e x c : Nat) : Prop :=
  1 ≤ x ∧ ∃ q, StartState e q ∧ c = configCode q 0 (inputTape x (bitLength x - 1))

theorem StartState.unique {e q q' : Nat} (h : StartState e q) (h' : StartState e q') : q = q' := by
  rcases h with ⟨m, t, hh, hv⟩ | ⟨hn, rfl⟩
  · rcases h' with ⟨m', t', hh', _⟩ | ⟨hn, _⟩
    · exact (hh.unique hh').2.1
    · exact (hn hv).elim
  · rcases h' with ⟨_, _, _, hv⟩ | ⟨_, rfl⟩
    · exact (hn hv).elim
    · rfl

theorem initial_certificate (e x c : Nat) :
    (∃ m, m ≤ e + x + c + 2 ∧ ∃ s, s ≤ e + x + c + 2 ∧
      ∃ t, t ≤ e + x + c + 2 ∧ ∃ R, R ≤ e + x + c + 2 ∧
      (1 ≤ x ∧ R = inputTape x (bitLength x - 1)) ∧
      ((ValidMachine e ∧ Header e m s t ∧ c = configCode s 0 R) ∨
        (¬ ValidMachine e ∧ c = configCode 2 0 R))) ↔ Initial e x c := by
  constructor
  · rintro ⟨m, _, s, _, t, _, R, _, ⟨hx, rfl⟩, h⟩
    refine ⟨hx, ?_⟩
    rcases h with ⟨hv, hh, hc⟩ | ⟨hn, hc⟩
    · exact ⟨s, Or.inl ⟨m, t, hh, hv⟩, hc⟩
    · exact ⟨2, Or.inr ⟨hn, rfl⟩, hc⟩
  · rintro ⟨hx, q, hs, hc⟩
    have hR := (configCode_bounds q 0 (inputTape x (bitLength x - 1))).2.2
    rw [← hc] at hR
    rcases hs with ⟨m, t, hh, hv⟩ | ⟨hn, rfl⟩
    · obtain ⟨hm, hq, ht⟩ := hh.bounds
      exact ⟨m, by omega, q, by omega, t, by omega, _, by omega,
        ⟨hx, rfl⟩, Or.inl ⟨hv, hh, hc⟩⟩
    · exact ⟨0, by omega, 0, by omega, 0, by omega, _, by omega,
        ⟨hx, rfl⟩, Or.inr ⟨hn, hc⟩⟩

theorem init_truth (e x c : ATerm) (ρ : NEnv) :
    (init e x c).truth ρ ↔ Initial (e.eval ρ) (x.eval ρ) (c.eval ρ) := by
  let ts := (e + x + c + 2) :: [e, x, c]
  have ht (t : ATerm) (h : t ∈ ts) (σ : NEnv) (v n : Nat) (hv : fresh ts ≤ v) :
      t.eval (σ.set v n) = t.eval σ := eval_set_ge_fresh h σ v n hv
  have he := ht e (by simp [ts])
  have hx := ht x (by simp [ts])
  have hc := ht c (by simp [ts])
  dsimp only [ts] at he hx hc
  simp only [init, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.neg, Formula.bot, Formula.truth, inputStack_truth,
    machineValid_truth, machineHeader_truth, configT_eval, ATerm.eval, NEnv.set_same,
    Nat.zero_ne_one, imp_false]
  simp (disch := omega) only [he, hx, hc, NEnv.set, if_neg]
  simp only [ite_true]
  exact initial_certificate _ _ _

theorem Initial.exists (e x : Nat) (hx : 1 ≤ x) : ∃ c, Initial e x c := by
  classical
  by_cases hv : ValidMachine e
  · obtain ⟨m, s, t, hh, hr⟩ := hv
    exact ⟨_, hx, s, Or.inl ⟨m, t, hh, ⟨m, s, t, hh, hr⟩⟩, rfl⟩
  · exact ⟨_, hx, 2, Or.inr ⟨hv, rfl⟩, rfl⟩

theorem Initial.unique {e x c c' : Nat} (h : Initial e x c) (h' : Initial e x c') : c = c' := by
  obtain ⟨_, q, hs, hc⟩ := h
  obtain ⟨_, q', hs', hc'⟩ := h'
  rw [hc, hc', hs.unique hs']

def RowAction (L tail q L' R' row : Nat) : Prop :=
  ∃ w, w ≤ 2 ∧ ∃ d, d ≤ 2 ∧ row = rowCode q w d ∧ TapeMove L tail w d L' R'

theorem rowAction_truth (e c c' m L tail q L' R' row : ATerm) (ρ : NEnv) :
    (rowAction e c c' m L tail q L' R' row).truth ρ ↔
      RowAction (L.eval ρ) (tail.eval ρ) (q.eval ρ) (L'.eval ρ) (R'.eval ρ) (row.eval ρ) := by
  let ts := 2 :: [e, c, c', m, L, tail, q, L', R', row]
  have ht (t : ATerm) (h : t ∈ ts) (σ : NEnv) (v n : Nat) (hv : fresh ts ≤ v) :
      t.eval (σ.set v n) = t.eval σ := eval_set_ge_fresh h σ v n hv
  have hL := ht L (by simp [ts])
  have ht' := ht tail (by simp [ts])
  have hq := ht q (by simp [ts])
  have hL' := ht L' (by simp [ts])
  have hR' := ht R' (by simp [ts])
  have hr := ht row (by simp [ts])
  dsimp only [ts] at hL ht' hq hL' hR' hr
  simp only [rowAction, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, tapeAction_truth, ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hL, ht', hq, hL', hR', hr, NEnv.set, if_neg]
  simp only [ite_true, RowAction, rowCode]

def RunningStep (m t q L R q' L' R' : Nat) : Prop :=
  2 ≤ q ∧ q ≤ m + 1 ∧ R % 4 ≤ 2 ∧
    RowAction L (R / 4) q' L' R' (tableField t m (3 * (q - 2) + R % 4))

def MachineStep (e c c' : Nat) : Prop :=
  (¬ ValidMachine e ∧ c' = c) ∨
  (ValidMachine e ∧ ∃ m s t q L R q' L' R',
    Header e m s t ∧ c = configCode q L R ∧ c' = configCode q' L' R' ∧
      ((q ≤ 1 ∧ c' = c) ∨ RunningStep m t q L R q' L' R'))

private def StepCertificate (e c c' : Nat) : Prop :=
  ∃ m, m ≤ e + c + c' + 2 ∧ ∃ s, s ≤ e + c + c' + 2 ∧
  ∃ t, t ≤ e + c + c' + 2 ∧ ∃ q, q ≤ e + c + c' + 2 ∧
  ∃ L, L ≤ e + c + c' + 2 ∧ ∃ R, R ≤ e + c + c' + 2 ∧
  ∃ j, j ≤ e + c + c' + 2 ∧ ∃ tail, tail ≤ e + c + c' + 2 ∧
  ∃ read, read ≤ e + c + c' + 2 ∧ ∃ q', q' ≤ e + c + c' + 2 ∧
  ∃ L', L' ≤ e + c + c' + 2 ∧ ∃ R', R' ≤ e + c + c' + 2 ∧
  ∃ row, row ≤ e + c + c' + 2 ∧
    Header e m s t ∧ c = configCode q L R ∧ c' = configCode q' L' R' ∧
    ((q ≤ 1 ∧ c' = c) ∨ (q = j + 2 ∧ q ≤ m + 1 ∧ R = 4 * tail + read ∧ read ≤ 2 ∧
      (2 ^ ((3 * j + read) * rowWidth m) ≤ 2 * t + 2 ∧
        2 ^ rowWidth m ≤ 2 * t + 2 ∧ row = tableField t m (3 * j + read)) ∧
      RowAction L tail q' L' R' row))

theorem step_certificate (e c c' : Nat) (hv : ValidMachine e) :
    StepCertificate e c c' ↔ ∃ m s t q L R q' L' R',
      Header e m s t ∧ c = configCode q L R ∧ c' = configCode q' L' R' ∧
        ((q ≤ 1 ∧ c' = c) ∨ RunningStep m t q L R q' L' R') := by
  constructor
  · rintro ⟨m, _, s, _, t, _, q, _, L, _, R, _, j, _, tail, _, read, _, q', _, L', _, R', _,
      row, _, hh, hc, hc', hs⟩
    refine ⟨m, s, t, q, L, R, q', L', R', hh, hc, hc', ?_⟩
    rcases hs with hs | ⟨hq, hqm, hR, hr, hf, ha⟩
    · exact Or.inl hs
    · have hj : j = q - 2 := by omega
      have htail : R / 4 = tail := quotient_of_decomposition (by decide)
        (by simpa only [Nat.mul_comm] using hR) (by omega)
      have hread : R % 4 = read := by
        rw [hR, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : read < 4)]
      apply Or.inr
      refine ⟨by omega, hqm, by omega, ?_⟩
      rw [htail, hread, ← hj, ← hf.2.2]
      exact ha
  · rintro ⟨m, s, t, q, L, R, q', L', R', hh, hc, hc', hs⟩
    obtain ⟨hm, hstart, ht⟩ := hh.bounds
    have hcfg := configCode_bounds q L R
    have hcfg' := configCode_bounds q' L' R'
    rw [← hc] at hcfg
    rw [← hc'] at hcfg'
    rcases hs with hs | ⟨hq, hqm, hr, ha⟩
    · exact ⟨m, by omega, s, by omega, t, by omega, q, by omega, L, by omega, R, by omega,
        0, by omega, 0, by omega, 0, by omega, q', by omega, L', by omega, R', by omega,
        0, by omega, hh, hc, hc', Or.inl hs⟩
    · have hi : 3 * (q - 2) + R % 4 < 3 * m := by omega
      have hf := hv.rows hh _ hi
      have hrow : tableField t m (3 * (q - 2) + R % 4) ≤ t :=
        Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)
      have htail := Nat.div_le_self R 4
      refine ⟨m, by omega, s, by omega, t, by omega, q, by omega, L, by omega, R, by omega,
        q - 2, by omega, R / 4, by omega, R % 4, by omega, q', by omega,
        L', by omega, R', by omega, tableField t m (3 * (q - 2) + R % 4),
        by omega, hh, hc, hc', Or.inr ?_⟩
      exact ⟨by omega, hqm, (Nat.div_add_mod R 4).symm, hr, ⟨hf.1, hf.2.1, rfl⟩, ha⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem step_truth (e c c' : ATerm) (ρ : NEnv) :
    (step e c c').truth ρ ↔ MachineStep (e.eval ρ) (c.eval ρ) (c'.eval ρ) := by
  let ts := (e + c + c' + 2) :: [e, c, c']
  have ht (t : ATerm) (h : t ∈ ts) (σ : NEnv) (v n : Nat) (hv : fresh ts ≤ v) :
      t.eval (σ.set v n) = t.eval σ := eval_set_ge_fresh h σ v n hv
  have he := ht e (by simp [ts])
  have hc := ht c (by simp [ts])
  have hc' := ht c' (by simp [ts])
  dsimp only [ts] at he hc hc'
  simp only [step, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.neg, Formula.bot, Formula.truth, machineValid_truth,
    machineHeader_truth, configT_eval, ands_cons_truth, ands_nil_truth, and_true,
    field_truth, rowAction_truth, ATerm.eval, NEnv.set_same, Nat.zero_ne_one, imp_false]
  simp (disch := omega) only [he, hc, hc', NEnv.set, if_neg]
  simp only [ite_true]
  change ((¬ ValidMachine (e.eval ρ) ∧ c'.eval ρ = c.eval ρ) ∨
    (ValidMachine (e.eval ρ) ∧ StepCertificate (e.eval ρ) (c.eval ρ) (c'.eval ρ))) ↔ _
  unfold MachineStep
  constructor
  · rintro (h | ⟨hv, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hv, (step_certificate _ _ _ hv).mp h⟩
  · rintro (h | ⟨hv, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hv, (step_certificate _ _ _ hv).mpr h⟩

theorem RowAction.deterministic {L tail row q a b q' a' b' : Nat}
    (h : RowAction L tail q a b row) (h' : RowAction L tail q' a' b' row) :
    q = q' ∧ a = a' ∧ b = b' := by
  obtain ⟨w, hw, d, hd, he, ht⟩ := h
  obtain ⟨w', hw', d', hd', he', ht'⟩ := h'
  obtain ⟨hq, rfl, rfl⟩ := rowCode_inj hw hd hw' hd' (he.symm.trans he')
  exact ⟨hq, ht.deterministic ht'⟩

theorem MachineStep.deterministic {e c a b : Nat}
    (h : MachineStep e c a) (h' : MachineStep e c b) : a = b := by
  rcases h with ⟨hn, rfl⟩ | ⟨hv, m, s, t, q, L, R, qa, La, Ra, hh, hc, ha, hs⟩
  · rcases h' with ⟨_, rfl⟩ | ⟨hv, _⟩
    · rfl
    · exact (hn hv).elim
  · rcases h' with ⟨hn, _⟩ | ⟨_, m', s', t', q', L', R', qb, Lb, Rb, hh', hc', hb, hs'⟩
    · exact (hn hv).elim
    · obtain ⟨rfl, rfl, rfl⟩ := hh.unique hh'
      obtain ⟨rfl, rfl, rfl⟩ := configCode_inj.mp (hc.symm.trans hc')
      rcases hs with ⟨hq, hae⟩ | ⟨hq, _, _, hra⟩
      · rcases hs' with ⟨_, hbe⟩ | ⟨hq', _, _, _⟩
        · exact hae.trans hbe.symm
        · omega
      · rcases hs' with ⟨hq', _⟩ | ⟨_, _, _, hrb⟩
        · omega
        · obtain ⟨rfl, rfl, rfl⟩ := hra.deterministic hrb
          exact ha.trans hb.symm

end PNP.Intuitionistic.SATArithmetic
