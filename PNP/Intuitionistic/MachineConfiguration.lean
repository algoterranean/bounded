import PNP.Intuitionistic.PackedArithmetic

/-! Numerical configuration codes and the exact arithmetic tape-action
graph. These lemmas retain the three-symbol alphabet of the frozen encoding;
they do not identify it with a larger tape alphabet without a simulation. -/
namespace PNP.Intuitionistic.SATArithmetic

def pairCode (a b : Nat) : Nat := (a + b) * (a + b) + a
def configCode (q L R : Nat) : Nat := pairCode q (pairCode L R)

@[simp] theorem pairT_eval (a b : ATerm) (ρ : NEnv) :
    (pairT a b).eval ρ = pairCode (a.eval ρ) (b.eval ρ) := rfl

@[simp] theorem configT_eval (q L R : ATerm) (ρ : NEnv) :
    (configT q L R).eval ρ = configCode (q.eval ρ) (L.eval ρ) (R.eval ρ) := rfl

theorem le_pairCode_left (a b : Nat) : a ≤ pairCode a b := by unfold pairCode; omega

theorem le_pairCode_right (a b : Nat) : b ≤ pairCode a b := by
  have hs : a + b ≤ (a + b) * (a + b) := by
    by_cases h : a + b = 0
    · simp [h]
    · have := Nat.mul_le_mul_left (a + b) (show 1 ≤ a + b by omega)
      simpa using this
  unfold pairCode
  omega

private theorem pairCode_lt_of_sum_lt {a b c d : Nat} (h : a + b < c + d) :
    pairCode a b < pairCode c d := by
  let s := a + b
  let t := c + d
  have hm := Nat.mul_le_mul (show s + 1 ≤ t by omega) (show s + 1 ≤ t by omega)
  have he : (s + 1) * (s + 1) = s * s + s + s + 1 := by
    simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc]
  rw [he] at hm
  change s * s + a < t * t + c
  have : a ≤ s := Nat.le_add_right _ _
  omega

theorem pairCode_inj {a b c d : Nat} : pairCode a b = pairCode c d ↔ a = c ∧ b = d := by
  constructor
  · intro he
    have hs : a + b = c + d := by
      have h₁ : ¬ a + b < c + d := fun h => Nat.ne_of_lt (pairCode_lt_of_sum_lt h) he
      have h₂ : ¬ c + d < a + b := fun h => Nat.ne_of_lt (pairCode_lt_of_sum_lt h) he.symm
      omega
    unfold pairCode at he
    rw [hs] at he
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem configCode_inj {q L R q' L' R' : Nat} :
    configCode q L R = configCode q' L' R' ↔ q = q' ∧ L = L' ∧ R = R' := by
  simp only [configCode, pairCode_inj]

theorem configCode_bounds (q L R : Nat) :
    q ≤ configCode q L R ∧ L ≤ configCode q L R ∧ R ≤ configCode q L R :=
  ⟨le_pairCode_left _ _, Nat.le_trans (le_pairCode_left _ _) (le_pairCode_right _ _),
    Nat.le_trans (le_pairCode_right _ _) (le_pairCode_right _ _)⟩

theorem halt_truth (c b : ATerm) (ρ : NEnv) :
    (halt c b).truth ρ ↔ b.eval ρ ≤ 1 ∧ ∃ L R, c.eval ρ = configCode (b.eval ρ) L R := by
  let ts := c :: [c, b]
  have hc (σ : NEnv) (v n : Nat) (hv : fresh ts ≤ v) : c.eval (σ.set v n) = c.eval σ :=
    eval_set_ge_fresh (by simp [ts] : c ∈ ts) σ v n hv
  have hb (σ : NEnv) (v n : Nat) (hv : fresh ts ≤ v) : b.eval (σ.set v n) = b.eval σ :=
    eval_set_ge_fresh (by simp [ts] : b ∈ ts) σ v n hv
  dsimp only [ts] at hc hb
  simp only [halt, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, configT_eval, ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hc, hb, NEnv.set, if_neg]
  simp only [ite_true]
  constructor
  · rintro ⟨hb, L, _, R, _, hc⟩; exact ⟨hb, L, R, hc⟩
  · rintro ⟨hb, L, R, hc⟩
    have hs := configCode_bounds (b.eval ρ) L R
    exact ⟨hb, L, hc ▸ hs.2.1, R, hc ▸ hs.2.2, hc⟩

theorem halt_config (q L R b : Nat) (ρ : NEnv) :
    (halt (.num (configCode q L R)) (.num b)).truth ρ ↔ q = b ∧ b ≤ 1 := by
  rw [halt_truth]
  simp only [ATerm.eval, configCode_inj]
  constructor
  · rintro ⟨hb, _, _, hq, _, _⟩; exact ⟨hq, hb⟩
  · rintro ⟨rfl, hb⟩; exact ⟨hb, L, R, rfl, rfl, rfl⟩

theorem ors_nil_truth (ρ : NEnv) : (ors []).truth ρ ↔ False := by
  simp [ors, Formula.bot, Formula.truth, ATerm.eval]

theorem ors_cons_truth (A : Formula) (xs : List Formula) (ρ : NEnv) :
    (ors (A :: xs)).truth ρ ↔ A.truth ρ ∨ (ors xs).truth ρ := Iff.rfl

/-- Direction 0 moves left, 1 right, 2 stays; an invalid exposed left
symbol has no left move. The `next` argument is intentionally unused. -/
def TapeMove (L tail write dir L' R' : Nat) : Prop :=
  (dir = 0 ∧ L % 4 ≤ 2 ∧ L' = L / 4 ∧ R' = 4 * (4 * tail + write) + L % 4) ∨
  (dir = 1 ∧ L' = 4 * L + write ∧ R' = tail) ∨
  (dir = 2 ∧ L' = L ∧ R' = 4 * tail + write)

theorem tape_left_certificate (L tail write L' R' : Nat) :
    (∃ q, q ≤ L + 2 ∧ ∃ r, r ≤ L + 2 ∧
      L = 4 * q + r ∧ r ≤ 2 ∧ L' = q ∧ R' = 4 * (4 * tail + write) + r) ↔
    L % 4 ≤ 2 ∧ L' = L / 4 ∧ R' = 4 * (4 * tail + write) + L % 4 := by
  constructor
  · rintro ⟨q, _, r, _, he, hr, rfl, rfl⟩
    have hdiv := quotient_of_decomposition (by decide : 0 < 4)
      (by simpa only [Nat.mul_comm] using he) (by omega : r < 4)
    have hmod : L % 4 = r := by rw [he]; simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : r < 4)]
    simp [hdiv, hmod, hr]
  · rintro ⟨hr, rfl, rfl⟩
    exact ⟨L / 4, by have := Nat.div_le_self L 4; omega, L % 4,
      by have := Nat.mod_le L 4; omega, (Nat.div_add_mod L 4).symm, hr, rfl, rfl⟩

theorem tapeAction_truth (L tail write dir next L' R' : ATerm) (ρ : NEnv) :
    (tapeAction L tail write dir next L' R').truth ρ ↔
      TapeMove (L.eval ρ) (tail.eval ρ) (write.eval ρ) (dir.eval ρ) (L'.eval ρ) (R'.eval ρ) := by
  let ts := (L + 2) :: [L, tail, write, dir, next, L', R']
  have ht (t : ATerm) (h : t ∈ ts) (σ : NEnv) (v n : Nat) (hv : fresh ts ≤ v) :
      t.eval (σ.set v n) = t.eval σ := eval_set_ge_fresh h σ v n hv
  have hL := ht L (by simp [ts])
  have ht' := ht tail (by simp [ts])
  have hw := ht write (by simp [ts])
  have hL' := ht L' (by simp [ts])
  have hR' := ht R' (by simp [ts])
  dsimp only [ts] at hL ht' hw hL' hR'
  simp only [tapeAction, ors_cons_truth, ors_nil_truth, or_false, boundedN,
    List.range_succ, List.range_zero, List.nil_append, List.foldr_cons,
    List.foldr_nil, List.foldr_append, Nat.add_zero, Formula.bEx, Formula.truth,
    ands_cons_truth, ands_nil_truth, and_true, ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hL, ht', hw, hL', hR', NEnv.set, if_neg]
  simp only [ite_true, tape_left_certificate, TapeMove]

theorem TapeMove.deterministic {L t w d a b a' b' : Nat}
    (h : TapeMove L t w d a b) (h' : TapeMove L t w d a' b') : a = a' ∧ b = b' := by
  rcases h with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases h' with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

end PNP.Intuitionistic.SATArithmetic
