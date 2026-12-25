import PNP.Meta.PADKernel

/-!
# Camp 3, Pitch 4: proof codes, the checker relation, and the
# mixed HBL package

The code-local kernel meets its codes. Three layers:

**Code-level substitution** (`substTkC` / `substDC`): instantiation
of a de Bruijn binder computed *directly on Gödel numbers*, with the
commutation laws `substTkC_gnum` / `substDC_gnum`:

    `substDC k ⌜t⌝ ⌜A⌝ = ⌜substD k t A⌝`

— substitution and coding commute. This is the single piece of
arithmetic the checker needs beyond shape-matching (only `exi`
nodes use it, by the code-local design).

**The checker relation** (`IsProofC : Nat → Nat → Prop`): a
first-order relation on bare numbers — "`y` codes a kernel proof of
the formula coded by `x`" — one clause per kernel rule, each clause
pure arithmetic in `pair` and the constructor tags. ⭐ The forward
round-trip `isProofC_gnumDK`: every kernel proof tree codes to an
accepted number. (`gnumDK` assigns codes; conclusion codes are
computed compositionally — `gnumDF` needs no decoding.)

**The mixed HBL package** (`Prov_code x := ∃ y, IsProofC y x`):

- ⭐⭐ `hbl1_code`: `DKProvable A → Prov_code ⌜A⌝` — **derivability
  internalizes to code-existence**: the first honest HBL1 in the
  development, with a real (non-⊤, non-HOAS) provability predicate
  over faithful codes.
- ⭐ `hbl2_code`: `Prov_code ⌜A → B⌝ → Prov_code ⌜A⌝ →
  Prov_code ⌜B⌝` — internal modus ponens, by constructing the
  `mp`-node's code.
- `prov_code_ex`: the Σ₁ *introduction* shape on codes.

What remains for the full ledger (Pitch 5): checker *soundness*
(`IsProofC y ⌜A⌝ → DKProvable A`, by strong induction on `y` with
`decodeDF`), giving `Prov_code ⌜A⌝ ↔ DKProvable A` and the honest
`Con` statement; and the expression of `IsProofC` itself as a
`DFormula`, closing the loop to HBL3.
-/

namespace PNP.Meta.PA

-- ============================================================================
-- Section 1: formula- and term-code combinators
-- ============================================================================

def eqC (a b : Nat) : Nat := 5 * pair a b
def impC (a b : Nat) : Nat := 5 * pair a b + 1
def negC (a : Nat) : Nat := 5 * a + 2
def allC (a : Nat) : Nat := 5 * a + 3
def exC (a : Nat) : Nat := 5 * a + 4

def varC (n : Nat) : Nat := 5 * n
def zeroC : Nat := 1
def succC (a : Nat) : Nat := 5 * a + 2
def addC (a b : Nat) : Nat := 5 * pair a b + 3
def mulC (a b : Nat) : Nat := 5 * pair a b + 4

/-- Code of the `n`-th numeral. -/
def numC : Nat → Nat
  | 0 => zeroC
  | n + 1 => succC (numC n)

theorem numC_gnum : ∀ n, numC n = gnumTerm (PATerm.numeral n)
  | 0 => rfl
  | n + 1 => by
      show succC (numC n) = 5 * gnumTerm (PATerm.numeral n) + 2
      rw [show numC n = gnumTerm (PATerm.numeral n) from numC_gnum n]
      rfl

-- ============================================================================
-- Section 2: code-level substitution, and the commutation law
-- ============================================================================

/-- De Bruijn substitution on term codes. -/
def substTkC (k tc : Nat) : Nat → Nat
  | c =>
    if _h0 : c % 5 = 0 then
      if c / 5 < k then c else if c / 5 = k then tc else 5 * (c / 5 - 1)
    else if _h1 : c % 5 = 1 then c
    else if h2 : c % 5 = 2 then
      have : c / 5 < c := Nat.div_lt_self (by omega) (by decide)
      5 * substTkC k tc (c / 5) + 2
    else if h3 : c % 5 = 3 then
      have hlt : c / 5 < c := Nat.div_lt_self (by omega) (by decide)
      match h_u : unpair (c / 5) with
      | some (a, b) =>
        have h_ab := unpair_lt h_u
        have _ha : a < c := Nat.lt_trans h_ab.1 hlt
        have _hb : b < c := Nat.lt_trans h_ab.2 hlt
        5 * pair (substTkC k tc a) (substTkC k tc b) + 3
      | none => c
    else if h4 : c % 5 = 4 then
      have hlt : c / 5 < c := Nat.div_lt_self (by omega) (by decide)
      match h_u : unpair (c / 5) with
      | some (a, b) =>
        have h_ab := unpair_lt h_u
        have _ha : a < c := Nat.lt_trans h_ab.1 hlt
        have _hb : b < c := Nat.lt_trans h_ab.2 hlt
        5 * pair (substTkC k tc a) (substTkC k tc b) + 4
      | none => c
    else c

/-- De Bruijn substitution on formula codes (binders shift the
    level). -/
def substDC (k tc : Nat) : Nat → Nat
  | c =>
    if _h0 : c % 5 = 0 then
      match unpair (c / 5) with
      | some (a, b) => 5 * pair (substTkC k tc a) (substTkC k tc b)
      | none => c
    else if h1 : c % 5 = 1 then
      have hlt : c / 5 < c := Nat.div_lt_self (by omega) (by decide)
      match h_u : unpair (c / 5) with
      | some (a, b) =>
        have h_ab := unpair_lt h_u
        have _ha : a < c := Nat.lt_trans h_ab.1 hlt
        have _hb : b < c := Nat.lt_trans h_ab.2 hlt
        5 * pair (substDC k tc a) (substDC k tc b) + 1
      | none => c
    else if h2 : c % 5 = 2 then
      have : c / 5 < c := Nat.div_lt_self (by omega) (by decide)
      5 * substDC k tc (c / 5) + 2
    else if h3 : c % 5 = 3 then
      have : c / 5 < c := Nat.div_lt_self (by omega) (by decide)
      5 * substDC (k + 1) tc (c / 5) + 3
    else if h4 : c % 5 = 4 then
      have : c / 5 < c := Nat.div_lt_self (by omega) (by decide)
      5 * substDC (k + 1) tc (c / 5) + 4
    else c

/-- **Commutation on terms**: code-substitution computes the code of
    the substituted term. -/
theorem substTkC_gnum (k : Nat) (t : PATerm) :
    ∀ s : PATerm, substTkC k (gnumTerm t) (gnumTerm s) =
      gnumTerm (substTk k t s)
  | .var n => by
      show substTkC k (gnumTerm t) (5 * n + 0) =
        gnumTerm (if n < k then PATerm.var n else if n = k then t
          else .var (n - 1))
      unfold substTkC
      have h0 : (5 * n + 0) % 5 = 0 := by omega
      have hdiv : (5 * n + 0) / 5 = n := by omega
      rw [dif_pos h0, hdiv]
      by_cases h1 : n < k
      · rw [if_pos h1, if_pos h1]
        rfl
      · by_cases h2 : n = k
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
          show 5 * (n - 1) = 5 * (n - 1) + 0
          omega
  | .zero => by
      show substTkC k (gnumTerm t) 1 = gnumTerm PATerm.zero
      unfold substTkC
      rw [dif_neg (by omega : ¬ ((1 : Nat) % 5 = 0)),
        dif_pos (by omega : (1 : Nat) % 5 = 1)]
      rfl
  | .succ s => by
      show substTkC k (gnumTerm t) (5 * gnumTerm s + 2) =
        5 * gnumTerm (substTk k t s) + 2
      unfold substTkC
      have h0 : ¬ ((5 * gnumTerm s + 2) % 5 = 0) := by omega
      have h1 : ¬ ((5 * gnumTerm s + 2) % 5 = 1) := by omega
      have h2 : (5 * gnumTerm s + 2) % 5 = 2 := by omega
      have hdiv : (5 * gnumTerm s + 2) / 5 = gnumTerm s := by omega
      rw [dif_neg h0, dif_neg h1, dif_pos h2]
      show 5 * substTkC k (gnumTerm t) ((5 * gnumTerm s + 2) / 5) + 2 =
        5 * gnumTerm (substTk k t s) + 2
      rw [hdiv, substTkC_gnum k t s]
  | .add s u => by
      show substTkC k (gnumTerm t) (5 * pair (gnumTerm s) (gnumTerm u) + 3) =
        5 * pair (gnumTerm (substTk k t s)) (gnumTerm (substTk k t u)) + 3
      unfold substTkC
      have h0 : ¬ ((5 * pair (gnumTerm s) (gnumTerm u) + 3) % 5 = 0) := by omega
      have h1 : ¬ ((5 * pair (gnumTerm s) (gnumTerm u) + 3) % 5 = 1) := by omega
      have h2 : ¬ ((5 * pair (gnumTerm s) (gnumTerm u) + 3) % 5 = 2) := by omega
      have h3 : (5 * pair (gnumTerm s) (gnumTerm u) + 3) % 5 = 3 := by omega
      have hdiv : (5 * pair (gnumTerm s) (gnumTerm u) + 3) / 5 =
        pair (gnumTerm s) (gnumTerm u) := by omega
      rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3]
      have h_unp_eq : unpair ((5 * pair (gnumTerm s) (gnumTerm u) + 3) / 5) =
          some (gnumTerm s, gnumTerm u) := by
        rw [hdiv]; exact unpair_pair _ _
      split
      · next a b h_unp =>
        rw [h_unp_eq] at h_unp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h_unp)
        rw [substTkC_gnum k t s, substTkC_gnum k t u]
      · next h_unp =>
        rw [h_unp_eq] at h_unp
        exact absurd h_unp (by simp)
  | .mul s u => by
      show substTkC k (gnumTerm t) (5 * pair (gnumTerm s) (gnumTerm u) + 4) =
        5 * pair (gnumTerm (substTk k t s)) (gnumTerm (substTk k t u)) + 4
      unfold substTkC
      have h0 : ¬ ((5 * pair (gnumTerm s) (gnumTerm u) + 4) % 5 = 0) := by omega
      have h1 : ¬ ((5 * pair (gnumTerm s) (gnumTerm u) + 4) % 5 = 1) := by omega
      have h2 : ¬ ((5 * pair (gnumTerm s) (gnumTerm u) + 4) % 5 = 2) := by omega
      have h3 : ¬ ((5 * pair (gnumTerm s) (gnumTerm u) + 4) % 5 = 3) := by omega
      have h4 : (5 * pair (gnumTerm s) (gnumTerm u) + 4) % 5 = 4 := by omega
      have hdiv : (5 * pair (gnumTerm s) (gnumTerm u) + 4) / 5 =
        pair (gnumTerm s) (gnumTerm u) := by omega
      rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
      have h_unp_eq : unpair ((5 * pair (gnumTerm s) (gnumTerm u) + 4) / 5) =
          some (gnumTerm s, gnumTerm u) := by
        rw [hdiv]; exact unpair_pair _ _
      split
      · next a b h_unp =>
        rw [h_unp_eq] at h_unp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h_unp)
        rw [substTkC_gnum k t s, substTkC_gnum k t u]
      · next h_unp =>
        rw [h_unp_eq] at h_unp
        exact absurd h_unp (by simp)

/-- ⭐ **Commutation on formulas**: `substDC k ⌜t⌝ ⌜A⌝ =
    ⌜substD k t A⌝` — code-substitution and coding commute, binders
    included. -/
theorem substDC_gnum (t : PATerm) :
    ∀ (A : DFormula) (k : Nat),
      substDC k (gnumTerm t) (gnumDF A) = gnumDF (substD k t A)
  | .eq s u, k => by
      show substDC k (gnumTerm t) (5 * pair (gnumTerm s) (gnumTerm u)) =
        5 * pair (gnumTerm (substTk k t s)) (gnumTerm (substTk k t u))
      unfold substDC
      have h0 : (5 * pair (gnumTerm s) (gnumTerm u)) % 5 = 0 := by omega
      have hdiv : (5 * pair (gnumTerm s) (gnumTerm u)) / 5 =
        pair (gnumTerm s) (gnumTerm u) := by omega
      rw [dif_pos h0]
      have h_unp_eq : unpair ((5 * pair (gnumTerm s) (gnumTerm u)) / 5) =
          some (gnumTerm s, gnumTerm u) := by
        rw [hdiv]; exact unpair_pair _ _
      split
      · next a b h_unp =>
        rw [h_unp_eq] at h_unp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h_unp)
        rw [substTkC_gnum k t s, substTkC_gnum k t u]
      · next h_unp =>
        rw [h_unp_eq] at h_unp
        exact absurd h_unp (by simp)
  | .imp A B, k => by
      show substDC k (gnumTerm t) (5 * pair (gnumDF A) (gnumDF B) + 1) =
        5 * pair (gnumDF (substD k t A)) (gnumDF (substD k t B)) + 1
      unfold substDC
      have h0 : ¬ ((5 * pair (gnumDF A) (gnumDF B) + 1) % 5 = 0) := by omega
      have h1 : (5 * pair (gnumDF A) (gnumDF B) + 1) % 5 = 1 := by omega
      have hdiv : (5 * pair (gnumDF A) (gnumDF B) + 1) / 5 =
        pair (gnumDF A) (gnumDF B) := by omega
      rw [dif_neg h0, dif_pos h1]
      have h_unp_eq : unpair ((5 * pair (gnumDF A) (gnumDF B) + 1) / 5) =
          some (gnumDF A, gnumDF B) := by
        rw [hdiv]; exact unpair_pair _ _
      split
      · next a b h_unp =>
        rw [h_unp_eq] at h_unp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h_unp)
        rw [substDC_gnum t A k, substDC_gnum t B k]
      · next h_unp =>
        rw [h_unp_eq] at h_unp
        exact absurd h_unp (by simp)
  | .neg A, k => by
      show substDC k (gnumTerm t) (5 * gnumDF A + 2) =
        5 * gnumDF (substD k t A) + 2
      unfold substDC
      have h0 : ¬ ((5 * gnumDF A + 2) % 5 = 0) := by omega
      have h1 : ¬ ((5 * gnumDF A + 2) % 5 = 1) := by omega
      have h2 : (5 * gnumDF A + 2) % 5 = 2 := by omega
      have hdiv : (5 * gnumDF A + 2) / 5 = gnumDF A := by omega
      rw [dif_neg h0, dif_neg h1, dif_pos h2]
      show 5 * substDC k (gnumTerm t) ((5 * gnumDF A + 2) / 5) + 2 =
        5 * gnumDF (substD k t A) + 2
      rw [hdiv, substDC_gnum t A k]
  | .all A, k => by
      show substDC k (gnumTerm t) (5 * gnumDF A + 3) =
        5 * gnumDF (substD (k + 1) t A) + 3
      unfold substDC
      have h0 : ¬ ((5 * gnumDF A + 3) % 5 = 0) := by omega
      have h1 : ¬ ((5 * gnumDF A + 3) % 5 = 1) := by omega
      have h2 : ¬ ((5 * gnumDF A + 3) % 5 = 2) := by omega
      have h3 : (5 * gnumDF A + 3) % 5 = 3 := by omega
      have hdiv : (5 * gnumDF A + 3) / 5 = gnumDF A := by omega
      rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3]
      show 5 * substDC (k + 1) (gnumTerm t) ((5 * gnumDF A + 3) / 5) + 3 =
        5 * gnumDF (substD (k + 1) t A) + 3
      rw [hdiv, substDC_gnum t A (k + 1)]
  | .ex A, k => by
      show substDC k (gnumTerm t) (5 * gnumDF A + 4) =
        5 * gnumDF (substD (k + 1) t A) + 4
      unfold substDC
      have h0 : ¬ ((5 * gnumDF A + 4) % 5 = 0) := by omega
      have h1 : ¬ ((5 * gnumDF A + 4) % 5 = 1) := by omega
      have h2 : ¬ ((5 * gnumDF A + 4) % 5 = 2) := by omega
      have h3 : ¬ ((5 * gnumDF A + 4) % 5 = 3) := by omega
      have h4 : (5 * gnumDF A + 4) % 5 = 4 := by omega
      have hdiv : (5 * gnumDF A + 4) / 5 = gnumDF A := by omega
      rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
      show 5 * substDC (k + 1) (gnumTerm t) ((5 * gnumDF A + 4) / 5) + 4 =
        5 * gnumDF (substD (k + 1) t A) + 4
      rw [hdiv, substDC_gnum t A (k + 1)]

-- ============================================================================
-- Section 3: proof codes and the checker relation
-- ============================================================================

/-- Gödel number of a kernel proof tree. -/
def gnumDK : {A : DFormula} → DKProof A → Nat
  | _, .ident A => 22 * gnumDF A + 0
  | _, .k A B => 22 * pair (gnumDF A) (gnumDF B) + 1
  | _, .s A B C => 22 * pair (gnumDF A) (pair (gnumDF B) (gnumDF C)) + 2
  | _, .dn A => 22 * gnumDF A + 3
  | _, .dn_intro A => 22 * gnumDF A + 4
  | _, .contra A B p => 22 * pair (gnumDF A) (pair (gnumDF B) (gnumDK p)) + 5
  | _, .mp A B p q =>
      22 * pair (gnumDF A) (pair (gnumDF B) (pair (gnumDK p) (gnumDK q))) + 6
  | _, .eq_refl t => 22 * gnumTerm t + 7
  | _, .eq_symm_imp s t => 22 * pair (gnumTerm s) (gnumTerm t) + 8
  | _, .eq_trans_imp r s t =>
      22 * pair (gnumTerm r) (pair (gnumTerm s) (gnumTerm t)) + 9
  | _, .cong_succ_imp s t => 22 * pair (gnumTerm s) (gnumTerm t) + 10
  | _, .cong_add_left_imp s t u =>
      22 * pair (gnumTerm s) (pair (gnumTerm t) (gnumTerm u)) + 11
  | _, .cong_add_right_imp u s t =>
      22 * pair (gnumTerm u) (pair (gnumTerm s) (gnumTerm t)) + 12
  | _, .cong_mul_left_imp s t u =>
      22 * pair (gnumTerm s) (pair (gnumTerm t) (gnumTerm u)) + 13
  | _, .cong_mul_right_imp u s t =>
      22 * pair (gnumTerm u) (pair (gnumTerm s) (gnumTerm t)) + 14
  | _, .exi A n p => 22 * pair (gnumDF A) (pair n (gnumDK p)) + 15
  | _, .p_zero_ne_succ t => 22 * gnumTerm t + 16
  | _, .p_succ_inj s t => 22 * pair (gnumTerm s) (gnumTerm t) + 17
  | _, .p_add_zero t => 22 * gnumTerm t + 18
  | _, .p_add_succ s t => 22 * pair (gnumTerm s) (gnumTerm t) + 19
  | _, .p_mul_zero t => 22 * gnumTerm t + 20
  | _, .p_mul_succ s t => 22 * pair (gnumTerm s) (gnumTerm t) + 21

/-- **The checker relation**: `IsProofC y x` — "`y` codes a kernel
    proof of the formula coded by `x`". One clause per kernel rule,
    every clause pure arithmetic in `pair` and the tags; `exi` uses
    code-level substitution. A first-order relation on bare
    numbers. -/
inductive IsProofC : Nat → Nat → Prop where
  | ident (a : Nat) (ha : ∃ A : DFormula, gnumDF A = a) :
      IsProofC (22 * a + 0) (impC a a)
  | k (a b : Nat) (ha : ∃ A : DFormula, gnumDF A = a)
      (hb : ∃ B : DFormula, gnumDF B = b) :
      IsProofC (22 * pair a b + 1) (impC a (impC b a))
  | s (a b c : Nat) (ha : ∃ A : DFormula, gnumDF A = a)
      (hb : ∃ B : DFormula, gnumDF B = b)
      (hc : ∃ C : DFormula, gnumDF C = c) :
      IsProofC (22 * pair a (pair b c) + 2)
        (impC (impC a (impC b c)) (impC (impC a b) (impC a c)))
  | dn (a : Nat) (ha : ∃ A : DFormula, gnumDF A = a) :
      IsProofC (22 * a + 3) (impC (negC (negC a)) a)
  | dn_intro (a : Nat) (ha : ∃ A : DFormula, gnumDF A = a) :
      IsProofC (22 * a + 4) (impC a (negC (negC a)))
  | contra (a b p : Nat) :
      IsProofC p (impC a b) →
      IsProofC (22 * pair a (pair b p) + 5) (impC (negC b) (negC a))
  | mp (a b p q : Nat) :
      IsProofC p (impC a b) → IsProofC q a →
      IsProofC (22 * pair a (pair b (pair p q)) + 6) b
  | eq_refl (t : Nat) (ht : ∃ s : PATerm, gnumTerm s = t) :
      IsProofC (22 * t + 7) (eqC t t)
  | eq_symm_imp (s t : Nat) (hs : ∃ u : PATerm, gnumTerm u = s)
      (ht : ∃ u : PATerm, gnumTerm u = t) :
      IsProofC (22 * pair s t + 8) (impC (eqC s t) (eqC t s))
  | eq_trans_imp (r s t : Nat) (hr : ∃ u : PATerm, gnumTerm u = r)
      (hs : ∃ u : PATerm, gnumTerm u = s)
      (ht : ∃ u : PATerm, gnumTerm u = t) :
      IsProofC (22 * pair r (pair s t) + 9)
        (impC (eqC r s) (impC (eqC s t) (eqC r t)))
  | cong_succ_imp (s t : Nat) (hs : ∃ u : PATerm, gnumTerm u = s)
      (ht : ∃ u : PATerm, gnumTerm u = t) :
      IsProofC (22 * pair s t + 10)
        (impC (eqC s t) (eqC (succC s) (succC t)))
  | cong_add_left_imp (s t u : Nat) (hs : ∃ w : PATerm, gnumTerm w = s)
      (ht : ∃ w : PATerm, gnumTerm w = t)
      (hu : ∃ w : PATerm, gnumTerm w = u) :
      IsProofC (22 * pair s (pair t u) + 11)
        (impC (eqC s t) (eqC (addC s u) (addC t u)))
  | cong_add_right_imp (u s t : Nat) (hu : ∃ w : PATerm, gnumTerm w = u)
      (hs : ∃ w : PATerm, gnumTerm w = s)
      (ht : ∃ w : PATerm, gnumTerm w = t) :
      IsProofC (22 * pair u (pair s t) + 12)
        (impC (eqC s t) (eqC (addC u s) (addC u t)))
  | cong_mul_left_imp (s t u : Nat) (hs : ∃ w : PATerm, gnumTerm w = s)
      (ht : ∃ w : PATerm, gnumTerm w = t)
      (hu : ∃ w : PATerm, gnumTerm w = u) :
      IsProofC (22 * pair s (pair t u) + 13)
        (impC (eqC s t) (eqC (mulC s u) (mulC t u)))
  | cong_mul_right_imp (u s t : Nat) (hu : ∃ w : PATerm, gnumTerm w = u)
      (hs : ∃ w : PATerm, gnumTerm w = s)
      (ht : ∃ w : PATerm, gnumTerm w = t) :
      IsProofC (22 * pair u (pair s t) + 14)
        (impC (eqC s t) (eqC (mulC u s) (mulC u t)))
  | exi (a n p : Nat) (ha : ∃ A : DFormula, gnumDF A = a) :
      IsProofC p (substDC 0 (numC n) a) →
      IsProofC (22 * pair a (pair n p) + 15) (exC a)
  | p_zero_ne_succ (t : Nat) (ht : ∃ s : PATerm, gnumTerm s = t) :
      IsProofC (22 * t + 16) (negC (eqC zeroC (succC t)))
  | p_succ_inj (s t : Nat) (hs : ∃ u : PATerm, gnumTerm u = s)
      (ht : ∃ u : PATerm, gnumTerm u = t) :
      IsProofC (22 * pair s t + 17)
        (impC (eqC (succC s) (succC t)) (eqC s t))
  | p_add_zero (t : Nat) (ht : ∃ s : PATerm, gnumTerm s = t) :
      IsProofC (22 * t + 18) (eqC (addC t zeroC) t)
  | p_add_succ (s t : Nat) (hs : ∃ u : PATerm, gnumTerm u = s)
      (ht : ∃ u : PATerm, gnumTerm u = t) :
      IsProofC (22 * pair s t + 19)
        (eqC (addC s (succC t)) (succC (addC s t)))
  | p_mul_zero (t : Nat) (ht : ∃ s : PATerm, gnumTerm s = t) :
      IsProofC (22 * t + 20) (eqC (mulC t zeroC) zeroC)
  | p_mul_succ (s t : Nat) (hs : ∃ u : PATerm, gnumTerm u = s)
      (ht : ∃ u : PATerm, gnumTerm u = t) :
      IsProofC (22 * pair s t + 21)
        (eqC (mulC s (succC t)) (addC (mulC s t) s))

-- ============================================================================
-- Section 4: ⭐ the forward round-trip
-- ============================================================================

/-- ⭐ **Every kernel proof tree codes to an accepted number**: the
    checker relation accepts `gnumDK p` against the conclusion's
    formula code. The `exi` case is the commutation law. -/
theorem isProofC_gnumDK : ∀ {A : DFormula} (p : DKProof A),
    IsProofC (gnumDK p) (gnumDF A)
  | _, .ident A => IsProofC.ident (gnumDF A) ⟨A, rfl⟩
  | _, .k A B => IsProofC.k (gnumDF A) (gnumDF B) ⟨A, rfl⟩ ⟨B, rfl⟩
  | _, .s A B C =>
      IsProofC.s (gnumDF A) (gnumDF B) (gnumDF C) ⟨A, rfl⟩ ⟨B, rfl⟩ ⟨C, rfl⟩
  | _, .dn A => IsProofC.dn (gnumDF A) ⟨A, rfl⟩
  | _, .dn_intro A => IsProofC.dn_intro (gnumDF A) ⟨A, rfl⟩
  | _, .contra A B p =>
      IsProofC.contra (gnumDF A) (gnumDF B) (gnumDK p) (isProofC_gnumDK p)
  | _, .mp A B p q =>
      IsProofC.mp (gnumDF A) (gnumDF B) (gnumDK p) (gnumDK q)
        (isProofC_gnumDK p) (isProofC_gnumDK q)
  | _, .eq_refl t => IsProofC.eq_refl (gnumTerm t) ⟨t, rfl⟩
  | _, .eq_symm_imp s t =>
      IsProofC.eq_symm_imp (gnumTerm s) (gnumTerm t) ⟨s, rfl⟩ ⟨t, rfl⟩
  | _, .eq_trans_imp r s t =>
      IsProofC.eq_trans_imp (gnumTerm r) (gnumTerm s) (gnumTerm t)
        ⟨r, rfl⟩ ⟨s, rfl⟩ ⟨t, rfl⟩
  | _, .cong_succ_imp s t =>
      IsProofC.cong_succ_imp (gnumTerm s) (gnumTerm t) ⟨s, rfl⟩ ⟨t, rfl⟩
  | _, .cong_add_left_imp s t u =>
      IsProofC.cong_add_left_imp (gnumTerm s) (gnumTerm t) (gnumTerm u)
        ⟨s, rfl⟩ ⟨t, rfl⟩ ⟨u, rfl⟩
  | _, .cong_add_right_imp u s t =>
      IsProofC.cong_add_right_imp (gnumTerm u) (gnumTerm s) (gnumTerm t)
        ⟨u, rfl⟩ ⟨s, rfl⟩ ⟨t, rfl⟩
  | _, .cong_mul_left_imp s t u =>
      IsProofC.cong_mul_left_imp (gnumTerm s) (gnumTerm t) (gnumTerm u)
        ⟨s, rfl⟩ ⟨t, rfl⟩ ⟨u, rfl⟩
  | _, .cong_mul_right_imp u s t =>
      IsProofC.cong_mul_right_imp (gnumTerm u) (gnumTerm s) (gnumTerm t)
        ⟨u, rfl⟩ ⟨s, rfl⟩ ⟨t, rfl⟩
  | _, .exi A n p => by
      have ih := isProofC_gnumDK p
      have hcomm : substDC 0 (numC n) (gnumDF A) =
          gnumDF (A.inst (PATerm.numeral n)) := by
        rw [numC_gnum n]
        exact substDC_gnum (PATerm.numeral n) A 0
      exact IsProofC.exi (gnumDF A) n (gnumDK p) ⟨A, rfl⟩ (hcomm ▸ ih)
  | _, .p_zero_ne_succ t => IsProofC.p_zero_ne_succ (gnumTerm t) ⟨t, rfl⟩
  | _, .p_succ_inj s t =>
      IsProofC.p_succ_inj (gnumTerm s) (gnumTerm t) ⟨s, rfl⟩ ⟨t, rfl⟩
  | _, .p_add_zero t => IsProofC.p_add_zero (gnumTerm t) ⟨t, rfl⟩
  | _, .p_add_succ s t =>
      IsProofC.p_add_succ (gnumTerm s) (gnumTerm t) ⟨s, rfl⟩ ⟨t, rfl⟩
  | _, .p_mul_zero t => IsProofC.p_mul_zero (gnumTerm t) ⟨t, rfl⟩
  | _, .p_mul_succ s t =>
      IsProofC.p_mul_succ (gnumTerm s) (gnumTerm t) ⟨s, rfl⟩ ⟨t, rfl⟩

-- ============================================================================
-- Section 5: ⭐⭐ the mixed HBL package on codes
-- ============================================================================

/-- **Internal provability, meta form**: some number codes a kernel
    proof of the formula coded by `x`. -/
def Prov_code (x : Nat) : Prop := ∃ y, IsProofC y x

/-- ⭐⭐ **HBL1 on codes**: kernel derivability internalizes to
    code-existence — the first honest (non-⊤, faithfully coded)
    derivability condition in the development. -/
theorem hbl1_code {A : DFormula} (h : DKProvable A) :
    Prov_code (gnumDF A) := by
  rcases h with ⟨p⟩
  exact ⟨gnumDK p, isProofC_gnumDK p⟩

/-- ⭐ **HBL2 on codes**: internal modus ponens — from accepted codes
    for `A → B` and `A`, the `mp`-node's code is accepted for `B`.
    Pure code construction; no trees needed. -/
theorem hbl2_code {a b : Nat}
    (h1 : Prov_code (impC a b)) (h2 : Prov_code a) : Prov_code b := by
  rcases h1 with ⟨y1, hy1⟩
  rcases h2 with ⟨y2, hy2⟩
  exact ⟨22 * pair a (pair b (pair y1 y2)) + 6, IsProofC.mp a b y1 y2 hy1 hy2⟩

/-- Σ₁ introduction on codes: an accepted instance code yields an
    accepted existential code. -/
theorem prov_code_ex {a n p : Nat} (ha : ∃ A : DFormula, gnumDF A = a)
    (h : IsProofC p (substDC 0 (numC n) a)) : Prov_code (exC a) :=
  ⟨22 * pair a (pair n p) + 15, IsProofC.exi a n p ha h⟩

/-- The formula-level reading of HBL2. -/
theorem hbl2_formulas {A B : DFormula}
    (h1 : Prov_code (gnumDF (.imp A B))) (h2 : Prov_code (gnumDF A)) :
    Prov_code (gnumDF B) :=
  hbl2_code h1 h2

end PNP.Meta.PA
