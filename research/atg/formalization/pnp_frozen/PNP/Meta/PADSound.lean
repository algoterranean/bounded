import PNP.Meta.PADCode

/-!
# Camp 3, Pitch 5: checker soundness — provability IS
# code-acceptance, and the honest Con

The forward round-trip said every kernel proof is accepted by the
checker relation. This file proves the converse — **the checker
accepts nothing else** — and harvests the two theorems the whole
arithmetization climb was for:

- ⭐ `isProofC_sound`: every accepted code pair `(y, x)` decodes —
  `x` is the code of an actual formula, and that formula is
  kernel-provable. Induction over the checker relation; the `mp`
  and `contra` cases invert formula codes (`inv_impC`), and the
  `exi` case runs the substitution–coding commutation backwards.
- ⭐⭐ `prov_code_iff`: **`Prov_code ⌜A⌝ ↔ DKProvable A`** —
  provability and code-acceptance are the *same relation*. The
  internal provability predicate is faithful: no junk, no gaps.
- ⭐⭐ `con_code`: **`¬ Prov_code ⌜0 = 1⌝`** — the honest
  arithmetized consistency statement. This is a statement about
  bare numbers — "no number codes a kernel proof of `⌜0=1⌝`" — and
  it is TRUE, proved via faithfulness plus the kernel's semantic
  consistency. The sentence whose kernel-unprovability is Gödel II
  now exists and is machine-checked true.

With `hbl1_code`/`hbl2_code` (Pitch 4) and Σ₁-completeness
(`dksigma1_complete`), the concrete ledger now carries: an honest
provability predicate, faithful in both directions, satisfying HBL1
and HBL2, over a Σ₁-complete codable theory, with its consistency
statement formulated and true. The remaining summit (HBL3 / Löb /
Gödel II *internal*) needs `IsProofC` expressed as a `DFormula` —
the checker relation was built from `pair` arithmetic precisely so
that this is a matter of arithmetization, not redesign.
-/

namespace PNP.Meta.PA

-- ============================================================================
-- Section 1: code inversion
-- ============================================================================

/-- Inverting an implication code: only `imp` formulas code to
    `impC`-shapes, and the components match. -/
theorem inv_impC : ∀ (F : DFormula) {a b : Nat},
    gnumDF F = impC a b →
    ∃ A B, F = .imp A B ∧ gnumDF A = a ∧ gnumDF B = b
  | .imp A B, a, b, h => by
      have hp : pair (gnumDF A) (gnumDF B) = pair a b := by
        have : 5 * pair (gnumDF A) (gnumDF B) + 1 = 5 * pair a b + 1 := h
        omega
      obtain ⟨h1, h2⟩ := pair_injective hp
      exact ⟨A, B, rfl, h1, h2⟩
  | .eq s t, a, b, h => by
      have : 5 * pair (gnumTerm s) (gnumTerm t) = 5 * pair a b + 1 := h
      omega
  | .neg A, a, b, h => by
      have : 5 * gnumDF A + 2 = 5 * pair a b + 1 := h
      omega
  | .all A, a, b, h => by
      have : 5 * gnumDF A + 3 = 5 * pair a b + 1 := h
      omega
  | .ex A, a, b, h => by
      have : 5 * gnumDF A + 4 = 5 * pair a b + 1 := h
      omega

-- ============================================================================
-- Section 2: ⭐ checker soundness
-- ============================================================================

/-- ⭐ **Checker soundness**: every accepted pair decodes to an
    actual kernel-provable formula. -/
theorem isProofC_sound : ∀ {y x : Nat}, IsProofC y x →
    ∃ A : DFormula, gnumDF A = x ∧ DKProvable A := by
  intro y x h
  induction h with
  | ident a ha =>
      rcases ha with ⟨A, rfl⟩
      exact ⟨.imp A A, rfl, ⟨.ident A⟩⟩
  | k a b ha hb =>
      rcases ha with ⟨A, rfl⟩; rcases hb with ⟨B, rfl⟩
      exact ⟨.imp A (.imp B A), rfl, ⟨.k A B⟩⟩
  | s a b c ha hb hc =>
      rcases ha with ⟨A, rfl⟩; rcases hb with ⟨B, rfl⟩
      rcases hc with ⟨C, rfl⟩
      exact ⟨.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)), rfl,
        ⟨.s A B C⟩⟩
  | dn a ha =>
      rcases ha with ⟨A, rfl⟩
      exact ⟨.imp (.neg (.neg A)) A, rfl, ⟨.dn A⟩⟩
  | dn_intro a ha =>
      rcases ha with ⟨A, rfl⟩
      exact ⟨.imp A (.neg (.neg A)), rfl, ⟨.dn_intro A⟩⟩
  | contra a b p hp ih =>
      rcases ih with ⟨F, hF, hFp⟩
      rcases inv_impC F hF with ⟨A, B, rfl, rfl, rfl⟩
      exact ⟨.imp (.neg B) (.neg A), rfl, DKProvable.contra hFp⟩
  | mp a b p q hp hq ihp ihq =>
      rcases ihp with ⟨F, hF, hFp⟩
      rcases inv_impC F hF with ⟨A, B, rfl, rfl, rfl⟩
      rcases ihq with ⟨A', hA', hA'p⟩
      rw [gnumDF_injective hA'] at hA'p
      exact ⟨B, rfl, DKProvable.mp hFp hA'p⟩
  | eq_refl t ht =>
      rcases ht with ⟨s, rfl⟩
      exact ⟨.eq s s, rfl, ⟨.eq_refl s⟩⟩
  | eq_symm_imp s t hs ht =>
      rcases hs with ⟨u, rfl⟩; rcases ht with ⟨v, rfl⟩
      exact ⟨.imp (.eq u v) (.eq v u), rfl, ⟨.eq_symm_imp u v⟩⟩
  | eq_trans_imp r s t hr hs ht =>
      rcases hr with ⟨u, rfl⟩; rcases hs with ⟨v, rfl⟩
      rcases ht with ⟨w, rfl⟩
      exact ⟨.imp (.eq u v) (.imp (.eq v w) (.eq u w)), rfl,
        ⟨.eq_trans_imp u v w⟩⟩
  | cong_succ_imp s t hs ht =>
      rcases hs with ⟨u, rfl⟩; rcases ht with ⟨v, rfl⟩
      exact ⟨.imp (.eq u v) (.eq (.succ u) (.succ v)), rfl,
        ⟨.cong_succ_imp u v⟩⟩
  | cong_add_left_imp s t u hs ht hu =>
      rcases hs with ⟨a', rfl⟩; rcases ht with ⟨b', rfl⟩
      rcases hu with ⟨c', rfl⟩
      exact ⟨.imp (.eq a' b') (.eq (.add a' c') (.add b' c')), rfl,
        ⟨.cong_add_left_imp a' b' c'⟩⟩
  | cong_add_right_imp u s t hu hs ht =>
      rcases hu with ⟨a', rfl⟩; rcases hs with ⟨b', rfl⟩
      rcases ht with ⟨c', rfl⟩
      exact ⟨.imp (.eq b' c') (.eq (.add a' b') (.add a' c')), rfl,
        ⟨.cong_add_right_imp a' b' c'⟩⟩
  | cong_mul_left_imp s t u hs ht hu =>
      rcases hs with ⟨a', rfl⟩; rcases ht with ⟨b', rfl⟩
      rcases hu with ⟨c', rfl⟩
      exact ⟨.imp (.eq a' b') (.eq (.mul a' c') (.mul b' c')), rfl,
        ⟨.cong_mul_left_imp a' b' c'⟩⟩
  | cong_mul_right_imp u s t hu hs ht =>
      rcases hu with ⟨a', rfl⟩; rcases hs with ⟨b', rfl⟩
      rcases ht with ⟨c', rfl⟩
      exact ⟨.imp (.eq b' c') (.eq (.mul a' b') (.mul a' c')), rfl,
        ⟨.cong_mul_right_imp a' b' c'⟩⟩
  | exi a n p ha hp ih =>
      rcases ha with ⟨A, rfl⟩
      rcases ih with ⟨B, hB, hBp⟩
      have hcomm : substDC 0 (numC n) (gnumDF A) =
          gnumDF (A.inst (PATerm.numeral n)) := by
        rw [numC_gnum n]
        exact substDC_gnum (PATerm.numeral n) A 0
      rw [hcomm] at hB
      rw [gnumDF_injective hB] at hBp
      exact ⟨.ex A, rfl, DKProvable.exi A n hBp⟩
  | p_zero_ne_succ t ht =>
      rcases ht with ⟨s, rfl⟩
      exact ⟨.neg (.eq .zero (.succ s)), rfl, ⟨.p_zero_ne_succ s⟩⟩
  | p_succ_inj s t hs ht =>
      rcases hs with ⟨u, rfl⟩; rcases ht with ⟨v, rfl⟩
      exact ⟨.imp (.eq (.succ u) (.succ v)) (.eq u v), rfl,
        ⟨.p_succ_inj u v⟩⟩
  | p_add_zero t ht =>
      rcases ht with ⟨s, rfl⟩
      exact ⟨.eq (.add s .zero) s, rfl, ⟨.p_add_zero s⟩⟩
  | p_add_succ s t hs ht =>
      rcases hs with ⟨u, rfl⟩; rcases ht with ⟨v, rfl⟩
      exact ⟨.eq (.add u (.succ v)) (.succ (.add u v)), rfl,
        ⟨.p_add_succ u v⟩⟩
  | p_mul_zero t ht =>
      rcases ht with ⟨s, rfl⟩
      exact ⟨.eq (.mul s .zero) .zero, rfl, ⟨.p_mul_zero s⟩⟩
  | p_mul_succ s t hs ht =>
      rcases hs with ⟨u, rfl⟩; rcases ht with ⟨v, rfl⟩
      exact ⟨.eq (.mul u (.succ v)) (.add (.mul u v) u), rfl,
        ⟨.p_mul_succ u v⟩⟩

-- ============================================================================
-- Section 3: ⭐⭐ faithfulness, and the honest Con
-- ============================================================================

/-- ⭐⭐ **Provability IS code-acceptance**: the internal provability
    predicate is faithful in both directions — no junk (soundness),
    no gaps (`hbl1_code`). -/
theorem prov_code_iff (A : DFormula) :
    Prov_code (gnumDF A) ↔ DKProvable A := by
  constructor
  · rintro ⟨y, hy⟩
    rcases isProofC_sound hy with ⟨B, hB, hBp⟩
    rwa [gnumDF_injective hB] at hBp
  · exact hbl1_code

/-- ⭐⭐ **The honest arithmetized Con**: no number codes a kernel
    proof of `0 = 1`. A statement about bare numbers, true, and
    machine-checked — the sentence whose *kernel*-unprovability is
    Gödel II now exists in the development. -/
theorem con_code :
    ¬ Prov_code (gnumDF (.eq .zero (.succ .zero))) := by
  intro h
  exact DKProvable_consistent ((prov_code_iff _).mp h)

/-- The same statement in raw code combinators: the consistency
    sentence's code is `eqC zeroC (succC zeroC)`. -/
theorem con_code_raw : ¬ Prov_code (eqC zeroC (succC zeroC)) :=
  con_code

/-- Faithfulness transfers Σ₁-completeness to codes: a true closed
    existential (QF matrix) has an accepted code. -/
theorem prov_code_sigma1 (A : DFormula)
    (hqf : ∀ n, DQFClosed (A.inst (PATerm.numeral n)))
    (h : ∃ n, (A.inst (PATerm.numeral n)).evalD) :
    Prov_code (gnumDF (.ex A)) :=
  (prov_code_iff _).mpr (dksigma1_complete A hqf h)

end PNP.Meta.PA
