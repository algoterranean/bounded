import PNP.Intuitionistic.MachineConfiguration

/-! The six-register parser state and its faithful radix representation. -/
namespace PNP.Intuitionistic.SATArithmetic

structure ParserState where
  mode : Nat
  index : Nat
  seen : Nat
  clauseOK : Nat
  allOK : Nat
  openClause : Nat
  deriving DecidableEq, Repr

def ParserState.Valid (n : Nat) (s : ParserState) : Prop :=
  s.mode ≤ 5 ∧ s.index ≤ n ∧ s.seen ≤ n ∧ s.clauseOK ≤ 1 ∧ s.allOK ≤ 1 ∧ s.openClause ≤ 1

instance (n : Nat) (s : ParserState) : Decidable (s.Valid n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def ParserState.code (n : Nat) (s : ParserState) : Nat :=
  s.mode + (n + 8) * (s.index + (n + 8) * (s.seen + (n + 8) *
    (s.clauseOK + (n + 8) * (s.allOK + (n + 8) * s.openClause))))

def ParserState.initial : ParserState := ⟨0, 0, 0, 0, 1, 0⟩
def ParserState.final (seen : Nat) : ParserState := ⟨5, 0, seen, 0, 1, 0⟩

@[simp] theorem verifierRow_eval (n s j seen c a o : ATerm) (ρ : NEnv) :
    (verifierRow n s j seen c a o).eval ρ =
      (ParserState.mk (s.eval ρ) (j.eval ρ) (seen.eval ρ) (c.eval ρ) (a.eval ρ) (o.eval ρ)).code
        (n.eval ρ) := rfl

theorem verifierRowGraph_truth (n row s j seen c a o : ATerm) (ρ : NEnv) :
    (verifierRowGraph n row s j seen c a o).truth ρ ↔
      let state := ParserState.mk (s.eval ρ) (j.eval ρ) (seen.eval ρ) (c.eval ρ) (a.eval ρ) (o.eval ρ)
      state.Valid (n.eval ρ) ∧ row.eval ρ = state.code (n.eval ρ) := by
  simp only [verifierRowGraph, ands_cons_truth, ands_nil_truth, and_true,
    Formula.truth, verifierRow_eval, ATerm.eval, ParserState.Valid, and_assoc]

theorem radix_cons_inj {B a b c d : Nat} (ha : a < B) (hc : c < B)
    (he : a + B * b = c + B * d) : a = c ∧ b = d := by
  have hp : 0 < B := by omega
  have hm := congrArg (fun n => n % B) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hm
  have hd := congrArg (fun n => n / B) he
  simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc,
    Nat.zero_add] at hd
  exact ⟨hm, hd⟩

theorem ParserState.code_inj {n : Nat} {s t : ParserState}
    (hs : s.Valid n) (ht : t.Valid n) (he : s.code n = t.code n) : s = t := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := hs
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5⟩ := ht
  obtain ⟨h0, htail⟩ := radix_cons_inj (B := n + 8) (by omega) (by omega) he
  obtain ⟨h1, htail⟩ := radix_cons_inj (B := n + 8) (by omega) (by omega) htail
  obtain ⟨h2, htail⟩ := radix_cons_inj (B := n + 8) (by omega) (by omega) htail
  obtain ⟨h3, htail⟩ := radix_cons_inj (B := n + 8) (by omega) (by omega) htail
  obtain ⟨h4, h5⟩ := radix_cons_inj (B := n + 8) (by omega) (by omega) htail
  cases s; cases t
  simp_all only

private theorem radix_cons_lt {B a b bound : Nat} (ha : a < B) (hb : b < bound) :
    a + B * b < B * bound := by
  calc
    a + B * b < B + B * b := Nat.add_lt_add_right ha _
    _ = B * (b + 1) := by simp [Nat.mul_add, Nat.add_comm]
    _ ≤ B * bound := Nat.mul_le_mul_left B (by omega)

theorem ParserState.code_lt {n : Nat} {s : ParserState} (hs : s.Valid n) :
    s.code n < (n + 8) ^ 6 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
  have htail : s.openClause < n + 8 := by omega
  have h4' := radix_cons_lt (by omega : s.allOK < n + 8) htail
  have h3' := radix_cons_lt (by omega : s.clauseOK < n + 8) h4'
  have h2' := radix_cons_lt (by omega : s.seen < n + 8) h3'
  have h1' := radix_cons_lt (by omega : s.index < n + 8) h2'
  have h0' := radix_cons_lt (by omega : s.mode < n + 8) h1'
  simpa only [ParserState.code, Nat.pow_succ, Nat.pow_zero, Nat.mul_one,
    Nat.mul_assoc, Nat.one_mul] using h0'

def verifierWidth (n : Nat) : Nat := 8 * (bitLength (n + 8) + 1)

theorem ParserState.code_width {n : Nat} {s : ParserState} (hs : s.Valid n) :
    s.code n < 2 ^ verifierWidth n := by
  have hb := lt_two_pow_bitLength (n + 8)
  have hp : (n + 8) ^ 6 ≤ (2 ^ bitLength (n + 8)) ^ 6 :=
    Nat.pow_le_pow_left (Nat.le_of_lt hb) 6
  rw [← Nat.pow_mul] at hp
  exact Nat.lt_of_lt_of_le (ParserState.code_lt hs) (Nat.le_trans hp
    (Nat.pow_le_pow_right (by decide) (by unfold verifierWidth; omega)))

end PNP.Intuitionistic.SATArithmetic
