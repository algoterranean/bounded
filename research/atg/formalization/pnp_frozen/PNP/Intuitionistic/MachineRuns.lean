import PNP.Intuitionistic.MachineExecution

/-! The beta-coded arithmetic run formula is equivalent to an ordinary
finite execution of the decoded transition relation. The CRT construction
supplies run certificates; no bound on their numerical size is assumed. -/
namespace PNP.Intuitionistic.SATArithmetic

def Halted (c b : Nat) : Prop := b ≤ 1 ∧ ∃ L R, c = configCode b L R

def Execution (e x b length : Nat) : Prop :=
  ∃ trace : Nat → Nat, Initial e x (trace 0) ∧ Halted (trace length) b ∧
    ∀ i, i < length → MachineStep e (trace i) (trace (i + 1))

theorem execution_course (e x b length : Nat) :
    (∃ A B first last, A % (1 + B) = first ∧ Initial e x first ∧
      A % (1 + (length + 1) * B) = last ∧ Halted last b ∧
      ∀ i, i < length → MachineStep e (A % (1 + (i + 1) * B))
        (A % (1 + (i + 1 + 1) * B))) ↔ Execution e x b length := by
  constructor
  · rintro ⟨A, B, first, last, hf, hi, hl, hh, hs⟩
    refine ⟨fun i => A % (1 + (i + 1) * B), ?_, ?_, hs⟩
    · simpa only [Nat.zero_add, Nat.one_mul, hf] using hi
    · simpa only [hl] using hh
  · rintro ⟨trace, hi, hh, hs⟩
    obtain ⟨A, B, hc⟩ := PNP.Meta.PA.beta_exists_fn trace length
    have he (i : Nat) (hi : i ≤ length) : A % (1 + (i + 1) * B) = trace i := by
      simpa [PNP.Meta.PA.betaFn, Nat.add_comm] using hc i hi
    refine ⟨A, B, trace 0, trace length, ?_, hi, he length (Nat.le_refl _), hh, ?_⟩
    · simpa using he 0 (Nat.zero_le _)
    · intro i hlt
      rw [he i (by omega), he (i + 1) (by omega)]
      exact hs i hlt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem runWithin_truth (e x t b : ATerm) (ρ : NEnv) :
    (runWithin e x t b).truth ρ ↔
      ∃ length, length ≤ t.eval ρ ∧ Execution (e.eval ρ) (x.eval ρ) (b.eval ρ) length := by
  let s := fresh [e, x, t, b]
  let j := fresh (.var s :: [e, x, t, b, .var s, .var (s + 1), .var (s + 2), .var (s + 3), .var (s + 4)])
  let r := fresh [e, x, t, b, .var (s + 1), .var (s + 2), .var j]
  have hj : s + 4 < j := var_lt_fresh
    (by simp : ATerm.var (s + 4) ∈ .var s :: [e, x, t, b, .var s, .var (s + 1),
      .var (s + 2), .var (s + 3), .var (s + 4)]) (by simp [ATerm.vars])
  have hr : j < r := var_lt_fresh
    (by simp : ATerm.var j ∈ [e, x, t, b, .var (s + 1), .var (s + 2), .var j])
    (by simp [ATerm.vars])
  have ht (a : ATerm) (ha : a ∈ [e, x, t, b]) (σ : NEnv) (v n : Nat) (hv : s ≤ v) :
      a.eval (σ.set v n) = a.eval σ := eval_set_ge_fresh ha σ v n hv
  have he := ht e (by simp)
  have hx := ht x (by simp)
  have ht' := ht t (by simp)
  have hb := ht b (by simp)
  dsimp only [s, j, r] at hj hr he hx ht' hb
  simp only [runWithin, existsN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.truth, ands_cons_truth, ands_nil_truth, and_true,
    beta_truth, init_truth, halt_truth, forallLt_truth, step_truth, ATerm.eval,
    NEnv.set_same, Nat.zero_add, Nat.one_mul]
  simp (disch := omega) only [he, hx, ht', hb, NEnv.set, if_neg]
  simp only [ite_true, exists_and_left, exists_eq_left']
  have hc (length : Nat) := execution_course (e.eval ρ) (x.eval ρ) (b.eval ρ) length
  simp only [exists_and_left, exists_eq_left'] at hc
  exact exists_congr (fun length => and_congr Iff.rfl (hc length))

theorem execution_invalid {e x b length : Nat} (he : ¬ ValidMachine e) :
    ¬ Execution e x b length := by
  rintro ⟨trace, ⟨_, q, hs, hzero⟩, ⟨hb, L, R, hend⟩, hstep⟩
  have hq : q = 2 := by
    rcases hs with ⟨_, _, _, hv⟩ | ⟨_, hq⟩
    · exact (he hv).elim
    · exact hq
  have hstay : ∀ i, i ≤ length → trace i = trace 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
        intro hi
        have hs := hstep i (by omega)
        rcases hs with ⟨_, heq⟩ | ⟨hv, _⟩
        · exact heq.trans (ih (by omega))
        · exact (he hv).elim
  have hcodes := (hstay length (Nat.le_refl _)).trans hzero
  rw [hend] at hcodes
  have := (configCode_inj.mp hcodes).1
  omega

theorem runWithin_invalid (e x t b : ATerm) (ρ : NEnv) (he : ¬ ValidMachine (e.eval ρ)) :
    ¬ (runWithin e x t b).truth ρ := by
  rw [runWithin_truth]
  rintro ⟨_, _, h⟩
  exact execution_invalid he h

theorem execution_zero (e x b : Nat) : ¬ Execution e x b 0 := by
  rintro ⟨trace, ⟨_, q, hs, hinit⟩, ⟨hb, L, R, hhalt⟩, _⟩
  have hq : 2 ≤ q := by
    rcases hs with ⟨_, _, hh, _⟩ | ⟨_, rfl⟩
    · exact hh.2.2.1
    · exact Nat.le_refl _
  have := (configCode_inj.mp (hinit.symm.trans hhalt)).1
  omega

theorem runWithin_mono (e x t t' b : ATerm) (ρ : NEnv) (ht : t.eval ρ ≤ t'.eval ρ)
    (h : (runWithin e x t b).truth ρ) : (runWithin e x t' b).truth ρ := by
  rw [runWithin_truth] at h ⊢
  obtain ⟨length, hl, he⟩ := h
  exact ⟨length, Nat.le_trans hl ht, he⟩

theorem Execution.output_unique {e x a b length : Nat}
    (ha : Execution e x a length) (hb : Execution e x b length) : a = b := by
  obtain ⟨f, hfi, ⟨_, L, R, hfh⟩, hfs⟩ := ha
  obtain ⟨g, hgi, ⟨_, L', R', hgh⟩, hgs⟩ := hb
  have he : ∀ i, i ≤ length → f i = g i := by
    intro i
    induction i with
    | zero => intro _; exact hfi.unique hgi
    | succ i ih =>
        intro hi
        have hs := hfs i (by omega)
        rw [ih (by omega)] at hs
        exact hs.deterministic (hgs i (by omega))
  exact (configCode_inj.mp (hfh.symm.trans ((he length (Nat.le_refl _)).trans hgh))).1

end PNP.Intuitionistic.SATArithmetic
