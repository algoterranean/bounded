import PNP.Intuitionistic.InputTape

/-! Exact meanings and uniqueness properties for the frozen finite machine
header and transition rows. Arithmetic certificate bounds remain explicit. -/
namespace PNP.Intuitionistic.SATArithmetic

def rowWidth (m : Nat) : Nat := bitLength (m + 2) + 4
def tableField (table m i : Nat) : Nat := table / 2 ^ (i * rowWidth m) % 2 ^ rowWidth m
def rowCode (q w d : Nat) : Nat := 16 * q + 4 * w + d

def Header (e m start table : Nat) : Prop :=
  e = pairCode m (pairCode start table) ∧ 1 ≤ m ∧ 2 ≤ start ∧ start ≤ m + 1 ∧
    bitLength table = 3 * m * rowWidth m + 1

theorem machineHeader_truth (e m s t : ATerm) (ρ : NEnv) :
    (machineHeader e m s t).truth ρ ↔ Header (e.eval ρ) (m.eval ρ) (s.eval ρ) (t.eval ρ) := by
  simp only [machineHeader, ands_cons_truth, ands_nil_truth, and_true,
    Formula.truth, pairT_eval, ATerm.eval, Header, rowWidth]

theorem Header.unique {e m s t m' s' t' : Nat}
    (h : Header e m s t) (h' : Header e m' s' t') : m = m' ∧ s = s' ∧ t = t' :=
  (configCode_inj).mp (h.1.symm.trans h'.1)

theorem Header.bounds {e m s t : Nat} (h : Header e m s t) : m ≤ e ∧ s ≤ e ∧ t ≤ e :=
  h.1 ▸ configCode_bounds m s t

def ValidRow (table m i : Nat) : Prop :=
  2 ^ (i * rowWidth m) ≤ 2 * table + 2 ∧ 2 ^ rowWidth m ≤ 2 * table + 2 ∧
    ∃ q w d, q ≤ m + 1 ∧ w ≤ 2 ∧ d ≤ 2 ∧ tableField table m i = rowCode q w d

theorem rowValid_certificate (table m i : Nat) :
    (∃ v, v ≤ table + m + 2 ∧ ∃ q, q ≤ table + m + 2 ∧
      ∃ w, w ≤ table + m + 2 ∧ ∃ d, d ≤ table + m + 2 ∧
      (2 ^ (i * rowWidth m) ≤ 2 * table + 2 ∧ 2 ^ rowWidth m ≤ 2 * table + 2 ∧
        v = tableField table m i) ∧
      v = rowCode q w d ∧ q ≤ m + 1 ∧ w ≤ 2 ∧ d ≤ 2) ↔ ValidRow table m i := by
  constructor
  · rintro ⟨v, _, q, _, w, _, d, _, ⟨hi, hw, rfl⟩, he, hq, hw', hd⟩
    exact ⟨hi, hw, q, w, d, hq, hw', hd, he⟩
  · rintro ⟨hi, hw, q, w, d, hq, hw', hd, he⟩
    have hv : tableField table m i ≤ table :=
      Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)
    refine ⟨tableField table m i, by omega, q, by omega, w, by omega, d, by omega,
      ⟨hi, hw, rfl⟩, he, hq, hw', hd⟩

theorem rowValid_truth (table m i : ATerm) (ρ : NEnv) :
    (rowValid table m i).truth ρ ↔ ValidRow (table.eval ρ) (m.eval ρ) (i.eval ρ) := by
  let ts := (table + m + 2) :: [table, m, i]
  have ht (σ : NEnv) (v n : Nat) (hv : fresh ts ≤ v) : table.eval (σ.set v n) = table.eval σ :=
    eval_set_ge_fresh (by simp [ts] : table ∈ ts) σ v n hv
  have hm (σ : NEnv) (v n : Nat) (hv : fresh ts ≤ v) : m.eval (σ.set v n) = m.eval σ :=
    eval_set_ge_fresh (by simp [ts] : m ∈ ts) σ v n hv
  have hi (σ : NEnv) (v n : Nat) (hv : fresh ts ≤ v) : i.eval (σ.set v n) = i.eval σ :=
    eval_set_ge_fresh (by simp [ts] : i ∈ ts) σ v n hv
  dsimp only [ts] at ht hm hi
  simp only [rowValid, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, ands_cons_truth, ands_nil_truth, and_true,
    field_truth, ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [ht, hm, hi, NEnv.set, if_neg]
  simp only [ite_true]
  exact rowValid_certificate _ _ _

def ValidMachine (e : Nat) : Prop :=
  ∃ m s t, Header e m s t ∧ ∀ i, i < 3 * m → ValidRow t m i

theorem ValidMachine.rows {e m s t : Nat} (h : ValidMachine e) (hh : Header e m s t)
    (i : Nat) (hi : i < 3 * m) : ValidRow t m i := by
  obtain ⟨m', s', t', hh', hr⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := hh'.unique hh
  exact hr i hi

theorem machineValid_truth (e : ATerm) (ρ : NEnv) :
    (machineValid e).truth ρ ↔ ValidMachine (e.eval ρ) := by
  let s := fresh [e, e]
  let j := fresh (3 * .var s :: [e, .var s, .var (s + 1), .var (s + 2)])
  have hj : s + 2 < j := var_lt_fresh
    (by simp : ATerm.var (s + 2) ∈ 3 * .var s :: [e, .var s, .var (s + 1), .var (s + 2)])
    (by simp [ATerm.vars])
  have he (σ : NEnv) (v n : Nat) (hv : s ≤ v) : e.eval (σ.set v n) = e.eval σ :=
    eval_set_ge_fresh (by simp : e ∈ [e, e]) σ v n hv
  dsimp only [s, j] at hj he
  simp only [machineValid, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, machineHeader_truth, forallLt_truth, rowValid_truth,
    ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [he, NEnv.set, if_neg]
  simp only [ite_true]
  constructor
  · rintro ⟨m, _, s, _, t, _, h, hr⟩; exact ⟨m, s, t, h, hr⟩
  · rintro ⟨m, s, t, h, hr⟩
    exact ⟨m, h.bounds.1, s, h.bounds.2.1, t, h.bounds.2.2, h, hr⟩

theorem rowCode_decode (q w d : Nat) (hw : w ≤ 2) (hd : d ≤ 2) :
    rowCode q w d / 16 = q ∧ rowCode q w d / 4 % 4 = w ∧ rowCode q w d % 4 = d := by
  have h16 : rowCode q w d = q * 16 + (4 * w + d) := by
    simp [rowCode, Nat.mul_comm, Nat.add_assoc]
  have h4 : rowCode q w d = (4 * q + w) * 4 + d := by
    simp only [rowCode, Nat.add_mul]
    omega
  refine ⟨quotient_of_decomposition (by decide) h16 (by omega), ?_, ?_⟩
  · rw [quotient_of_decomposition (by decide) h4 (by omega), Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (by omega : w < 4)]
  · rw [h4, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (by omega : d < 4)]

theorem rowCode_inj {q w d q' w' d' : Nat}
    (hw : w ≤ 2) (hd : d ≤ 2) (hw' : w' ≤ 2) (hd' : d' ≤ 2)
    (h : rowCode q w d = rowCode q' w' d') : q = q' ∧ w = w' ∧ d = d' := by
  have ha := rowCode_decode q w d hw hd
  have hb := rowCode_decode q' w' d' hw' hd'
  rw [h] at ha
  exact ⟨ha.1.symm.trans hb.1, ha.2.1.symm.trans hb.2.1, ha.2.2.symm.trans hb.2.2⟩

end PNP.Intuitionistic.SATArithmetic
