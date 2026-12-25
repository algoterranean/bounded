import PNP.Meta.PATermCoding

/-! First-order arithmetic syntax with de Bruijn binders, environment semantics,
and faithful natural-number coding. This module is independent of the HOAS
bridge and all historical provability assumptions. -/

namespace PNP.Meta.PA

-- ============================================================================
-- Section 1: de Bruijn formulas and their semantics
-- ============================================================================

/-- First-order arithmetic formulas with **de Bruijn binders**:
    `all A` and `ex A` bind index `0` in `A`. Terms are the existing
    `PATerm`s, their `var` indices read as de Bruijn variables. -/
inductive DFormula : Type where
  | eq  (s t : PATerm)
  | imp (A B : DFormula)
  | neg (A : DFormula)
  | all (A : DFormula)
  | ex  (A : DFormula)
  deriving DecidableEq, Repr

/-- Term evaluation under an environment. -/
def PATerm.evalE (ρ : Nat → Nat) : PATerm → Nat
  | .var n => ρ n
  | .zero => 0
  | .succ t => PATerm.evalE ρ t + 1
  | .add s t => PATerm.evalE ρ s + PATerm.evalE ρ t
  | .mul s t => PATerm.evalE ρ s * PATerm.evalE ρ t

/-- Push a value onto an environment (de Bruijn binding). -/
def pushE (n : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => n
  | i + 1 => ρ i

/-- Formula evaluation under an environment. -/
def DFormula.evalE (ρ : Nat → Nat) : DFormula → Prop
  | .eq s t => s.evalE ρ = t.evalE ρ
  | .imp A B => DFormula.evalE ρ A → DFormula.evalE ρ B
  | .neg A => ¬ DFormula.evalE ρ A
  | .all A => ∀ n : Nat, DFormula.evalE (pushE n ρ) A
  | .ex A => ∃ n : Nat, DFormula.evalE (pushE n ρ) A

theorem PATerm.evalE_ext {ρ ρ' : Nat → Nat} (h : ∀ i, ρ i = ρ' i) :
    ∀ t : PATerm, t.evalE ρ = t.evalE ρ'
  | .var n => h n
  | .zero => rfl
  | .succ t => by
      show t.evalE ρ + 1 = t.evalE ρ' + 1
      rw [PATerm.evalE_ext h t]
  | .add s t => by
      show s.evalE ρ + t.evalE ρ = s.evalE ρ' + t.evalE ρ'
      rw [PATerm.evalE_ext h s, PATerm.evalE_ext h t]
  | .mul s t => by
      show s.evalE ρ * t.evalE ρ = s.evalE ρ' * t.evalE ρ'
      rw [PATerm.evalE_ext h s, PATerm.evalE_ext h t]

theorem DFormula.evalE_ext : ∀ (A : DFormula) {ρ ρ' : Nat → Nat},
    (∀ i, ρ i = ρ' i) → (A.evalE ρ ↔ A.evalE ρ')
  | .eq s t, _, _, h => by
      show s.evalE _ = t.evalE _ ↔ s.evalE _ = t.evalE _
      rw [PATerm.evalE_ext h s, PATerm.evalE_ext h t]
  | .imp A B, _, _, h => by
      show (A.evalE _ → B.evalE _) ↔ (A.evalE _ → B.evalE _)
      rw [DFormula.evalE_ext A h, DFormula.evalE_ext B h]
  | .neg A, _, _, h => by
      show (¬ A.evalE _) ↔ (¬ A.evalE _)
      rw [DFormula.evalE_ext A h]
  | .all A, ρ, ρ', h => by
      show (∀ n, A.evalE (pushE n ρ)) ↔ (∀ n, A.evalE (pushE n ρ'))
      constructor
      · intro hk n
        exact (DFormula.evalE_ext A (fun i => by
          cases i with
          | zero => rfl
          | succ i => exact h i)).mp (hk n)
      · intro hk n
        exact (DFormula.evalE_ext A (fun i => by
          cases i with
          | zero => rfl
          | succ i => exact (h i).symm)).mp (hk n)
  | .ex A, ρ, ρ', h => by
      show (∃ n, A.evalE (pushE n ρ)) ↔ (∃ n, A.evalE (pushE n ρ'))
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (DFormula.evalE_ext A (fun i => by
          cases i with
          | zero => rfl
          | succ i => exact h i)).mp hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, (DFormula.evalE_ext A (fun i => by
          cases i with
          | zero => rfl
          | succ i => exact (h i).symm)).mp hn⟩

-- ============================================================================
-- Section 2: ⭐ faithful Gödel coding — quantifiers included
-- ============================================================================

/-- Gödel number of a de Bruijn formula: mod-5 constructor tags over
    the verified pairing. Nothing is lossy — binders are plain
    subtrees. -/
def gnumDF : DFormula → Nat
  | .eq s t => 5 * pair (gnumTerm s) (gnumTerm t)
  | .imp A B => 5 * pair (gnumDF A) (gnumDF B) + 1
  | .neg A => 5 * gnumDF A + 2
  | .all A => 5 * gnumDF A + 3
  | .ex A => 5 * gnumDF A + 4

/-- Total decoder for de Bruijn formulas. -/
def decodeDF : Nat → Option DFormula
  | v =>
    if _h0 : v % 5 = 0 then
      match unpair (v / 5) with
      | some (a, b) =>
        match decodeTerm a, decodeTerm b with
        | some s, some t => some (.eq s t)
        | _, _ => none
      | none => none
    else if h1 : v % 5 = 1 then
      have hv : 0 < v := by omega
      have h_lt : v / 5 < v := Nat.div_lt_self hv (by decide)
      match h_u : unpair (v / 5) with
      | some (a, b) =>
        have h_ab := unpair_lt h_u
        have _ha : a < v := Nat.lt_trans h_ab.1 h_lt
        have _hb : b < v := Nat.lt_trans h_ab.2 h_lt
        match decodeDF a, decodeDF b with
        | some A, some B => some (.imp A B)
        | _, _ => none
      | none => none
    else if h2 : v % 5 = 2 then
      have hv : 0 < v := by omega
      have _h_lt : v / 5 < v := Nat.div_lt_self hv (by decide)
      (decodeDF (v / 5)).map .neg
    else if h3 : v % 5 = 3 then
      have hv : 0 < v := by omega
      have _h_lt : v / 5 < v := Nat.div_lt_self hv (by decide)
      (decodeDF (v / 5)).map .all
    else if h4 : v % 5 = 4 then
      have hv : 0 < v := by omega
      have _h_lt : v / 5 < v := Nat.div_lt_self hv (by decide)
      (decodeDF (v / 5)).map .ex
    else none

/-- ⭐ **The round-trip, on ALL formulas — quantifiers included**:
    `decodeDF (gnumDF A) = some A`. The theorem HOAS could not
    have. -/
theorem decodeDF_gnumDF : ∀ (A : DFormula), decodeDF (gnumDF A) = some A
  | .eq s t => by
      show decodeDF (5 * pair (gnumTerm s) (gnumTerm t)) = some (.eq s t)
      unfold decodeDF
      have h_mod : (5 * pair (gnumTerm s) (gnumTerm t)) % 5 = 0 := by omega
      have h_div : (5 * pair (gnumTerm s) (gnumTerm t)) / 5 =
          pair (gnumTerm s) (gnumTerm t) := by omega
      simp only [dif_pos h_mod]
      have h_unp_eq : unpair ((5 * pair (gnumTerm s) (gnumTerm t)) / 5) =
          some (gnumTerm s, gnumTerm t) := by
        rw [h_div]; exact unpair_pair _ _
      split
      · next a b h_unp =>
        rw [h_unp_eq] at h_unp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h_unp)
        rw [decodeTerm_gnumTerm s, decodeTerm_gnumTerm t]
      · next h_unp =>
        rw [h_unp_eq] at h_unp
        exact absurd h_unp (by simp)
  | .imp A B => by
      show decodeDF (5 * pair (gnumDF A) (gnumDF B) + 1) = some (.imp A B)
      unfold decodeDF
      have h_mod : (5 * pair (gnumDF A) (gnumDF B) + 1) % 5 = 1 := by omega
      have h0 : ¬ ((5 * pair (gnumDF A) (gnumDF B) + 1) % 5 = 0) := by omega
      have h_div : (5 * pair (gnumDF A) (gnumDF B) + 1) / 5 =
          pair (gnumDF A) (gnumDF B) := by omega
      simp only [dif_neg h0, dif_pos h_mod]
      have h_unp_eq : unpair ((5 * pair (gnumDF A) (gnumDF B) + 1) / 5) =
          some (gnumDF A, gnumDF B) := by
        rw [h_div]; exact unpair_pair _ _
      split
      · next a b h_unp =>
        rw [h_unp_eq] at h_unp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h_unp)
        rw [decodeDF_gnumDF A, decodeDF_gnumDF B]
      · next h_unp =>
        rw [h_unp_eq] at h_unp
        exact absurd h_unp (by simp)
  | .neg A => by
      show decodeDF (5 * gnumDF A + 2) = some (.neg A)
      unfold decodeDF
      have h_mod : (5 * gnumDF A + 2) % 5 = 2 := by omega
      have h0 : ¬ ((5 * gnumDF A + 2) % 5 = 0) := by omega
      have h1 : ¬ ((5 * gnumDF A + 2) % 5 = 1) := by omega
      have h_div : (5 * gnumDF A + 2) / 5 = gnumDF A := by omega
      simp only [dif_neg h0, dif_neg h1, dif_pos h_mod, h_div,
        decodeDF_gnumDF A, Option.map]
  | .all A => by
      show decodeDF (5 * gnumDF A + 3) = some (.all A)
      unfold decodeDF
      have h_mod : (5 * gnumDF A + 3) % 5 = 3 := by omega
      have h0 : ¬ ((5 * gnumDF A + 3) % 5 = 0) := by omega
      have h1 : ¬ ((5 * gnumDF A + 3) % 5 = 1) := by omega
      have h2 : ¬ ((5 * gnumDF A + 3) % 5 = 2) := by omega
      have h_div : (5 * gnumDF A + 3) / 5 = gnumDF A := by omega
      simp only [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h_mod, h_div,
        decodeDF_gnumDF A, Option.map]
  | .ex A => by
      show decodeDF (5 * gnumDF A + 4) = some (.ex A)
      unfold decodeDF
      have h_mod : (5 * gnumDF A + 4) % 5 = 4 := by omega
      have h0 : ¬ ((5 * gnumDF A + 4) % 5 = 0) := by omega
      have h1 : ¬ ((5 * gnumDF A + 4) % 5 = 1) := by omega
      have h2 : ¬ ((5 * gnumDF A + 4) % 5 = 2) := by omega
      have h3 : ¬ ((5 * gnumDF A + 4) % 5 = 3) := by omega
      have h_div : (5 * gnumDF A + 4) / 5 = gnumDF A := by omega
      simp only [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3,
        dif_pos h_mod, h_div, decodeDF_gnumDF A, Option.map]

/-- Faithful coding: `gnumDF` is injective on all formulas. -/
theorem gnumDF_injective {A B : DFormula} (h : gnumDF A = gnumDF B) :
    A = B := by
  have hA := decodeDF_gnumDF A
  rw [h, decodeDF_gnumDF B] at hA
  exact (Option.some.inj hA).symm

end PNP.Meta.PA
