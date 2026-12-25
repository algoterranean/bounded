import PNP.Intuitionistic.SATArithmetic
import PNP.Intuitionistic.FeasibleLength
import PNP.Meta.PACourse

/-! Semantic lemmas for the frozen arithmetic certificate encoding.
These connect finite syntax to numerical operations; no machine simulation or
SAT-decider assertion is used as an axiom.
-/
namespace PNP.Intuitionistic

theorem ATerm.eval_congr (t : ATerm) {ρ σ : NEnv}
    (h : ∀ v, v ∈ t.vars → ρ v = σ v) : t.eval ρ = t.eval σ := by
  induction t <;> simp_all [ATerm.vars, ATerm.eval]

theorem Formula.truth_congr (A : Formula) {ρ σ : NEnv}
    (h : ∀ v, v ∈ A.freeVars → ρ v = σ v) : A.truth ρ ↔ A.truth σ := by
  induction A generalizing ρ σ with
  | eq s t | le s t =>
      have hs := s.eval_congr (ρ := ρ) (σ := σ) (fun v hv => h v (by simp [freeVars, hv]))
      have ht := t.eval_congr (ρ := ρ) (σ := σ) (fun v hv => h v (by simp [freeVars, hv]))
      simp only [truth, hs, ht]
  | conj A B iha ihb | disj A B iha ihb | imp A B iha ihb =>
      have ha := iha (ρ := ρ) (σ := σ) (fun v hv => h v (by simp [freeVars, hv]))
      have hb := ihb (ρ := ρ) (σ := σ) (fun v hv => h v (by simp [freeVars, hv]))
      simp only [truth, ha, hb]
  | all v A ih | ex v A ih =>
      have he (n : Nat) : A.truth (ρ.set v n) ↔ A.truth (σ.set v n) := by
        apply ih
        intro j hj
        by_cases hv : j = v
        · simp [NEnv.set, hv]
        · simp only [NEnv.set, if_neg hv]
          exact h j (by simp [freeVars, hj, hv])
      simp only [truth, he]

namespace SATArithmetic

private theorem fold_max_ge (xs : List Nat) (b : Nat) : b ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      exact Nat.le_trans (Nat.le_max_left b x) (ih (max b x))

private theorem mem_le_fold_max {xs : List Nat} (b : Nat) {v : Nat} (h : v ∈ xs) :
    v ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => simp at h
  | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_trans (Nat.le_max_right b v) (fold_max_ge xs (max b v))
      · exact ih (max b x) h

theorem var_lt_fresh {ts : List ATerm} {t : ATerm} (ht : t ∈ ts)
    {v : Nat} (hv : v ∈ t.vars) : v < fresh ts := by
  have hm : v ∈ ts.flatMap ATerm.vars := List.mem_flatMap.mpr ⟨t, ht, hv⟩
  have := mem_le_fold_max 0 hm
  unfold fresh
  omega

theorem eval_set_fresh {ts : List ATerm} {t : ATerm} (ht : t ∈ ts)
    (ρ : NEnv) (offset n : Nat) :
    t.eval (ρ.set (fresh ts + offset) n) = t.eval ρ := by
  apply t.eval_set_of_not_mem
  intro hm
  have := var_lt_fresh ht hm
  omega

theorem eval_set_ge_fresh {ts : List ATerm} {t : ATerm} (ht : t ∈ ts)
    (ρ : NEnv) (v n : Nat) (hv : fresh ts ≤ v) :
    t.eval (ρ.set v n) = t.eval ρ := by
  apply t.eval_set_of_not_mem
  intro hm
  have := var_lt_fresh ht hm
  omega

@[simp] theorem ands_truth (xs : List Formula) (ρ : NEnv) :
    (ands xs).truth ρ ↔ ∀ A ∈ xs, A.truth ρ := by
  induction xs with
  | nil => simp [ands, Formula.top, Formula.truth, ATerm.eval]
  | cons A xs ih => simpa [ands, Formula.truth] using and_congr (Iff.rfl (a := A.truth ρ)) ih

theorem ands_nil_truth (ρ : NEnv) : (ands []).truth ρ ↔ True := by
  simp

theorem ands_cons_truth (A : Formula) (xs : List Formula) (ρ : NEnv) :
    (ands (A :: xs)).truth ρ ↔ A.truth ρ ∧ (ands xs).truth ρ := Iff.rfl

theorem existsN_one_truth (ts : List ATerm) (body : (Nat → ATerm) → Formula) (ρ : NEnv) :
    (existsN ts 1 body).truth ρ ↔
      ∃ a, (body (fun i => .var (fresh ts + i))).truth (ρ.set (fresh ts) a) := Iff.rfl

theorem existsN_two_truth (ts : List ATerm) (body : (Nat → ATerm) → Formula) (ρ : NEnv) :
    (existsN ts 2 body).truth ρ ↔
      ∃ a b, (body (fun i => .var (fresh ts + i))).truth
        ((ρ.set (fresh ts) a).set (fresh ts + 1) b) := Iff.rfl

theorem forallLt_truth (avoid : List ATerm) (t : ATerm) (body : ATerm → Formula)
    (ρ : NEnv) :
    (forallLt avoid t body).truth ρ ↔
      ∀ i, i < t.eval ρ → (body (.var (fresh (t :: avoid)))).truth
        (ρ.set (fresh (t :: avoid)) i) := by
  have ht (i : Nat) := eval_set_fresh (ts := t :: avoid) (by simp : t ∈ t :: avoid) ρ 0 i
  simp only [Nat.add_zero] at ht
  simp only [forallLt, Formula.bAll, Formula.truth, Formula.lt, ATerm.eval, NEnv.set_same]
  change (∀ i, i ≤ t.eval (ρ.set _ i) → i + 1 ≤ t.eval (ρ.set _ i) → _) ↔ _
  simp only [ht]
  constructor
  · intro h i hi; exact h i (by omega) (by omega)
  · intro h i _ hi; exact h i (by omega)

/-- The numeral boundary used by pow2 has exactly its intended meaning. -/
theorem pow2_boundary (i p : Nat) :
    (∃ q, q ≤ p ∧ p = q + 1 ∧ bitLength q = i ∧ bitLength p = i + 1) ↔ p = 2 ^ i := by
  constructor
  · rintro ⟨q, _, hp, hq, hlen⟩
    have hup : q < 2 ^ i := by simpa [hq] using lt_two_pow_bitLength q
    have hp0 : p ≠ 0 := by omega
    have hlo : 2 ^ i ≤ p := by
      have : p.log2 = i := by simpa [bitLength, hp0] using hlen
      simpa [this] using Nat.log2_self_le hp0
    omega
  · rintro rfl
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    refine ⟨2 ^ i - 1, by omega, by omega, ?_, bitLength_two_pow i⟩
    apply Nat.le_antisymm
    · exact bitLength_le_of_lt_pow (by omega)
    · by_cases hi : i = 0
      · omega
      · have hprev : 2 ^ (i - 1) ≤ 2 ^ i - 1 := by
          have hg := Nat.pow_lt_pow_right (by decide : 1 < 2) (show i - 1 < i by omega)
          omega
        have hn : 2 ^ i - 1 ≠ 0 := by
          have := Nat.one_lt_two_pow hi
          omega
        have hl := (Nat.le_log2 hn).mpr hprev
        simp only [bitLength, if_neg hn]
        omega

theorem pow2_truth (i p : ATerm) (ρ : NEnv) :
    (pow2 i p).truth ρ ↔ p.eval ρ = 2 ^ i.eval ρ := by
  let ts := p :: [i, p]
  have hi (q : Nat) := eval_set_fresh (ts := ts) (by simp [ts] : i ∈ ts) ρ 0 q
  have hp (q : Nat) := eval_set_fresh (ts := ts) (by simp [ts] : p ∈ ts) ρ 0 q
  simp only [Nat.add_zero] at hi hp
  simp only [pow2, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, Nat.add_zero, Formula.bEx, Formula.truth,
    ATerm.eval, NEnv.set_same]
  change (∃ q, p.eval (ρ.set (fresh ts) q) ≥ q ∧
    p.eval (ρ.set (fresh ts) q) = q + 1 ∧ bitLength q = i.eval (ρ.set (fresh ts) q) ∧
    bitLength (p.eval (ρ.set (fresh ts) q)) = i.eval (ρ.set (fresh ts) q) + 1) ↔ _
  simp only [hi, hp]
  exact pow2_boundary _ _

/-- The unbounded beta certificate is exactly the numerical remainder graph. -/
theorem beta_truth (A B i r : ATerm) (ρ : NEnv) :
    (beta A B i r).truth ρ ↔ A.eval ρ % (1 + (i.eval ρ + 1) * B.eval ρ) = r.eval ρ := by
  let ts := [A, B, i, r]
  have ha (q : Nat) := eval_set_fresh (ts := ts) (by simp [ts] : A ∈ ts) ρ 0 q
  have hb (q : Nat) := eval_set_fresh (ts := ts) (by simp [ts] : B ∈ ts) ρ 0 q
  have hi (q : Nat) := eval_set_fresh (ts := ts) (by simp [ts] : i ∈ ts) ρ 0 q
  have hr (q : Nat) := eval_set_fresh (ts := ts) (by simp [ts] : r ∈ ts) ρ 0 q
  simp only [Nat.add_zero] at ha hb hi hr
  simp only [beta, existsN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, Nat.add_zero, Formula.lt, Formula.truth,
    ATerm.eval, NEnv.set_same]
  change (r.eval ρ + 1 ≤ 1 + (i.eval ρ + 1) * B.eval ρ ∧
    ∃ q, A.eval (ρ.set (fresh ts) q) = q * (1 + (i.eval (ρ.set (fresh ts) q) + 1) *
      B.eval (ρ.set (fresh ts) q)) + r.eval (ρ.set (fresh ts) q)) ↔ _
  simp only [ha, hb, hi, hr]
  constructor
  · rintro ⟨hr, q, hq⟩
    rw [hq]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show r.eval ρ < 1 + (i.eval ρ + 1) * B.eval ρ by omega)]
  · intro h
    have hpos : 0 < 1 + (i.eval ρ + 1) * B.eval ρ := by omega
    refine ⟨?_, A.eval ρ / (1 + (i.eval ρ + 1) * B.eval ρ), ?_⟩
    · have := Nat.mod_lt (A.eval ρ) hpos
      omega
    · have := Nat.mod_add_div (A.eval ρ) (1 + (i.eval ρ + 1) * B.eval ρ)
      rw [h, Nat.mul_comm] at this
      omega

/-- Numerical course invariant, independently of the formula representation. -/
theorem power_course_iff (u k t : Nat) :
    (∃ A B, A % (1 + B) = 1 ∧ A % (1 + (k + 1) * B) = t ∧
      ∀ i, i < k → A % (1 + (i + 1 + 1) * B) = u * (A % (1 + (i + 1) * B))) ↔
    t = u ^ k := by
  constructor
  · rintro ⟨A, B, hzero, hend, hstep⟩
    have hi : ∀ i, i ≤ k → A % (1 + (i + 1) * B) = u ^ i := by
      intro i
      induction i with
      | zero => simpa using (fun _ : 0 ≤ k => hzero)
      | succ i ih =>
          intro hik
          rw [hstep i (by omega), ih (by omega), Nat.pow_succ, Nat.mul_comm]
    exact hend.symm.trans (hi k (Nat.le_refl k))
  · rintro rfl
    obtain ⟨A, B, h⟩ := PNP.Meta.PA.beta_exists_fn (fun i => u ^ i) k
    have he (i : Nat) (hi : i ≤ k) : A % (1 + (i + 1) * B) = u ^ i := by
      simpa [PNP.Meta.PA.betaFn, Nat.add_comm] using h i hi
    refine ⟨A, B, ?_, he k (Nat.le_refl _), ?_⟩
    · simpa using he 0 (Nat.zero_le _)
    · intro i hi
      rw [he (i + 1) (by omega), he i (by omega), Nat.pow_succ, Nat.mul_comm]

theorem power_truth (u k t : ATerm) (ρ : NEnv) :
    (power u k t).truth ρ ↔ t.eval ρ = u.eval ρ ^ k.eval ρ := by
  let s := fresh [u, k, t]
  let j := fresh (k :: [u, k, t, .var s, .var (s + 1)])
  let r := fresh [u, k, t, .var s, .var (s + 1), .var j]
  have hsj : s + 1 < j := var_lt_fresh
    (by simp : ATerm.var (s + 1) ∈ k :: [u, k, t, .var s, .var (s + 1)]) (by simp [ATerm.vars])
  have hjr : j < r := var_lt_fresh
    (by simp : ATerm.var j ∈ [u, k, t, .var s, .var (s + 1), .var j]) (by simp [ATerm.vars])
  have hu (σ : NEnv) (v n : Nat) (hv : s ≤ v) : u.eval (σ.set v n) = u.eval σ :=
    eval_set_ge_fresh (by simp : u ∈ [u, k, t]) σ v n hv
  have hk (σ : NEnv) (v n : Nat) (hv : s ≤ v) : k.eval (σ.set v n) = k.eval σ :=
    eval_set_ge_fresh (by simp : k ∈ [u, k, t]) σ v n hv
  have ht (σ : NEnv) (v n : Nat) (hv : s ≤ v) : t.eval (σ.set v n) = t.eval σ :=
    eval_set_ge_fresh (by simp : t ∈ [u, k, t]) σ v n hv
  simp only [power, existsN_two_truth, ands_cons_truth, ands_nil_truth,
    beta_truth, forallLt_truth, and_true]
  simp only [Formula.truth, ATerm.eval, NEnv.set_same, Nat.add_zero, Nat.zero_add, Nat.one_mul]
  change (∃ A B,
    ((ρ.set s A).set (s + 1) B) s % (1 + B) = 1 ∧
    ((ρ.set s A).set (s + 1) B) s %
      (1 + (k.eval ((ρ.set s A).set (s + 1) B) + 1) * B) =
      t.eval ((ρ.set s A).set (s + 1) B) ∧
    ∀ i, i < k.eval ((ρ.set s A).set (s + 1) B) →
      ∃ a b,
        (((((ρ.set s A).set (s + 1) B).set j i).set r a).set (r + 1) b) s %
          (1 + ((((((ρ.set s A).set (s + 1) B).set j i).set r a).set (r + 1) b) j + 1) *
            (((((ρ.set s A).set (s + 1) B).set j i).set r a).set (r + 1) b) (s + 1)) =
              (((((ρ.set s A).set (s + 1) B).set j i).set r a).set (r + 1) b) r ∧
        (((((ρ.set s A).set (s + 1) B).set j i).set r a).set (r + 1) b) s %
          (1 + ((((((ρ.set s A).set (s + 1) B).set j i).set r a).set (r + 1) b) j + 1 + 1) *
            (((((ρ.set s A).set (s + 1) B).set j i).set r a).set (r + 1) b) (s + 1)) = b ∧
        b = u.eval (((((ρ.set s A).set (s + 1) B).set j i).set r a).set (r + 1) b) *
          (((((ρ.set s A).set (s + 1) B).set j i).set r a).set (r + 1) b) r) ↔ _
  simp (disch := omega) only [hu, hk, ht]
  simp (disch := omega) only [NEnv.set, if_neg]
  simp only [ite_true, exists_and_left, exists_eq_left']
  exact power_course_iff _ _ _
end SATArithmetic
end PNP.Intuitionistic
