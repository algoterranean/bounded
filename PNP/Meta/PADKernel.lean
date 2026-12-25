import PNP.Meta.PAFormulaSyntax

/-!
# Camp 3, Pitch 3: the codable kernel

The finitary kernel (`PAKernel`) still spoke the HOAS formula
language, so its `exi` nodes carried Lean functions — uncodable.
With de Bruijn formulas in hand (`PADeBruijn`), this file recasts
the kernel over `DFormula`: **`DKProof`, a finitary calculus whose
every node is first-order data** — formulas, terms, numerals,
nothing else. Every proof tree is now faithfully Gödel-codable in
principle; Pitch 4 writes the codes and the checker.

Infrastructure: closed-term de Bruijn substitution — `substTk` /
`substD` / `DFormula.inst` (instantiate the outermost binder;
closed substituends need no lifting), with the evaluation laws
`substTk_evalE`, `substD_evalE`, `inst_evalE` connecting
substitution to environment push.

The calculus is **code-local by design**: propositional
combinators, the equality calculus as implication *axiom schemas*
(`eq_trans_imp`, `cong_*_imp` — transitivity and congruence carry
their whole content in the conclusion's shape, so a checker
verifies each node by pure arithmetic on codes, no substitution),
**numeral-witness existential introduction** (`exi`, the Σ₁ rule,
carrying only a `Nat` — the single rule whose check needs
code-level instantiation), and term-instantiated Peano schemas.
Equality reasoning downstream is one `mp` per step; no side
conditions anywhere.

Camp 1, re-climbed a third time — now in fully codable form:

- `DKProof_sound` / `DKProvable_consistent`;
- `dkadd_numerals` / `dkmul_numerals` / `dknumeral_ne` /
  `dkeval_closed`;
- ⭐ `dkqf_complete`: the codable kernel decides every closed
  quantifier-free formula;
- ⭐⭐ `dksigma1_complete` / `dksigma1_iff`: **Σ₁-completeness of
  the codable kernel** — true closed existentials with QF matrices
  have finite, first-order-data proof trees; kernel Σ₁ theorems are
  exactly the true ones.

With this, the mixed HBL target is fully set up: `Prov_internal`
will assert code-existence of `DKProof` trees, and HBL1 will be an
instance of `dksigma1_complete` — a true Σ₁ fact about codes,
provable by the very kernel the codes describe.
-/

namespace PNP.Meta.PA

-- ============================================================================
-- Section 1: closed-term de Bruijn substitution
-- ============================================================================

/-- Substitute closed `t` for de Bruijn index `k`, shifting higher
    indices down (the binder is consumed). -/
def substTk (k : Nat) (t : PATerm) : PATerm → PATerm
  | .var n => if n < k then .var n else if n = k then t else .var (n - 1)
  | .zero => .zero
  | .succ s => .succ (substTk k t s)
  | .add s u => .add (substTk k t s) (substTk k t u)
  | .mul s u => .mul (substTk k t s) (substTk k t u)

def substD (k : Nat) (t : PATerm) : DFormula → DFormula
  | .eq s u => .eq (substTk k t s) (substTk k t u)
  | .imp A B => .imp (substD k t A) (substD k t B)
  | .neg A => .neg (substD k t A)
  | .all A => .all (substD (k + 1) t A)
  | .ex A => .ex (substD (k + 1) t A)

/-- Instantiate the outermost binder at a (closed) term. -/
def DFormula.inst (A : DFormula) (t : PATerm) : DFormula := substD 0 t A

theorem substTk_var0 (u : PATerm) : substTk 0 u (.var 0) = u := by
  show (if 0 < 0 then PATerm.var 0 else if 0 = 0 then u else .var (0 - 1)) = u
  rw [if_neg (by omega), if_pos rfl]

theorem substTk_closed (k : Nat) (t : PATerm) :
    ∀ (s : PATerm), s.Closed → substTk k t s = s
  | .var _, h => h.elim
  | .zero, _ => rfl
  | .succ s, h => by
      show PATerm.succ (substTk k t s) = .succ s
      rw [substTk_closed k t s h]
  | .add s u, h => by
      show PATerm.add (substTk k t s) (substTk k t u) = .add s u
      rw [substTk_closed k t s h.1, substTk_closed k t u h.2]
  | .mul s u, h => by
      show PATerm.mul (substTk k t s) (substTk k t u) = .mul s u
      rw [substTk_closed k t s h.1, substTk_closed k t u h.2]

/-- Closed terms evaluate identically in every environment. -/
theorem closed_evalE : ∀ (t : PATerm), t.Closed →
    ∀ ρ : Nat → Nat, t.evalE ρ = t.eval
  | .var _, h, _ => h.elim
  | .zero, _, _ => rfl
  | .succ t, h, ρ => by
      show t.evalE ρ + 1 = t.eval + 1
      rw [closed_evalE t h ρ]
  | .add s t, h, ρ => by
      show s.evalE ρ + t.evalE ρ = s.eval + t.eval
      rw [closed_evalE s h.1 ρ, closed_evalE t h.2 ρ]
  | .mul s t, h, ρ => by
      show s.evalE ρ * t.evalE ρ = s.eval * t.eval
      rw [closed_evalE s h.1 ρ, closed_evalE t h.2 ρ]

/-- Insert a value at position `k` of an environment. -/
def insertE (k v : Nat) (ρ : Nat → Nat) : Nat → Nat :=
  fun i => if i < k then ρ i else if i = k then v else ρ (i - 1)

theorem substTk_evalE (t : PATerm) (ht : t.Closed) :
    ∀ (s : PATerm) (k : Nat) (ρ : Nat → Nat),
      (substTk k t s).evalE ρ = s.evalE (insertE k t.eval ρ)
  | .var n, k, ρ => by
      show (if n < k then PATerm.var n else if n = k then t
        else .var (n - 1)).evalE ρ =
        (if n < k then ρ n else if n = k then t.eval else ρ (n - 1))
      by_cases h1 : n < k
      · rw [if_pos h1, if_pos h1]
        rfl
      · by_cases h2 : n = k
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
          exact closed_evalE t ht ρ
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
          rfl
  | .zero, _, _ => rfl
  | .succ s, k, ρ => by
      show (substTk k t s).evalE ρ + 1 = s.evalE _ + 1
      rw [substTk_evalE t ht s k ρ]
  | .add s u, k, ρ => by
      show (substTk k t s).evalE ρ + (substTk k t u).evalE ρ = _
      rw [substTk_evalE t ht s k ρ, substTk_evalE t ht u k ρ]
      rfl
  | .mul s u, k, ρ => by
      show (substTk k t s).evalE ρ * (substTk k t u).evalE ρ = _
      rw [substTk_evalE t ht s k ρ, substTk_evalE t ht u k ρ]
      rfl

theorem insertE_push (k v m : Nat) (ρ : Nat → Nat) :
    ∀ i, insertE (k + 1) v (pushE m ρ) i = pushE m (insertE k v ρ) i := by
  intro i
  cases i with
  | zero =>
      show (if 0 < k + 1 then pushE m ρ 0 else if (0 : Nat) = k + 1 then v
        else pushE m ρ (0 - 1)) = m
      rw [if_pos (by omega)]
      rfl
  | succ i =>
      show (if i + 1 < k + 1 then pushE m ρ (i + 1)
        else if i + 1 = k + 1 then v else pushE m ρ (i + 1 - 1)) =
        (if i < k then ρ i else if i = k then v else ρ (i - 1))
      by_cases h1 : i < k
      · rw [if_pos (by omega : i + 1 < k + 1), if_pos h1]
        rfl
      · by_cases h2 : i = k
        · rw [if_neg (by omega : ¬ (i + 1 < k + 1)),
            if_pos (by omega : i + 1 = k + 1), if_neg h1, if_pos h2]
        · rw [if_neg (by omega : ¬ (i + 1 < k + 1)),
            if_neg (by omega : ¬ (i + 1 = k + 1)), if_neg h1, if_neg h2]
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rfl

theorem substD_evalE (t : PATerm) (ht : t.Closed) :
    ∀ (A : DFormula) (k : Nat) (ρ : Nat → Nat),
      (substD k t A).evalE ρ ↔ A.evalE (insertE k t.eval ρ)
  | .eq s u, k, ρ => by
      show (substTk k t s).evalE ρ = (substTk k t u).evalE ρ ↔ _
      rw [substTk_evalE t ht s k ρ, substTk_evalE t ht u k ρ]
      exact Iff.rfl
  | .imp A B, k, ρ => by
      show ((substD k t A).evalE ρ → (substD k t B).evalE ρ) ↔ _
      rw [substD_evalE t ht A k ρ, substD_evalE t ht B k ρ]
      exact Iff.rfl
  | .neg A, k, ρ => by
      show (¬ (substD k t A).evalE ρ) ↔ _
      rw [substD_evalE t ht A k ρ]
      exact Iff.rfl
  | .all A, k, ρ => by
      show (∀ n, (substD (k + 1) t A).evalE (pushE n ρ)) ↔
        (∀ n, A.evalE (pushE n (insertE k t.eval ρ)))
      constructor
      · intro h n
        exact (DFormula.evalE_ext A (insertE_push k t.eval n ρ)).mp
          ((substD_evalE t ht A (k + 1) (pushE n ρ)).mp (h n))
      · intro h n
        apply (substD_evalE t ht A (k + 1) (pushE n ρ)).mpr
        exact (DFormula.evalE_ext A
          (fun i => (insertE_push k t.eval n ρ i).symm)).mp (h n)
  | .ex A, k, ρ => by
      show (∃ n, (substD (k + 1) t A).evalE (pushE n ρ)) ↔
        (∃ n, A.evalE (pushE n (insertE k t.eval ρ)))
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (DFormula.evalE_ext A (insertE_push k t.eval n ρ)).mp
          ((substD_evalE t ht A (k + 1) (pushE n ρ)).mp hn)⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, (substD_evalE t ht A (k + 1) (pushE n ρ)).mpr
          ((DFormula.evalE_ext A
            (fun i => (insertE_push k t.eval n ρ i).symm)).mp hn)⟩

/-- Instantiating the outermost binder is pushing the value. -/
theorem inst_evalE (t : PATerm) (ht : t.Closed) (A : DFormula)
    (ρ : Nat → Nat) :
    (A.inst t).evalE ρ ↔ A.evalE (pushE t.eval ρ) := by
  refine (substD_evalE t ht A 0 ρ).trans (DFormula.evalE_ext A (fun i => ?_))
  cases i with
  | zero =>
      show (if (0 : Nat) < 0 then ρ 0 else if (0 : Nat) = 0 then t.eval
        else ρ (0 - 1)) = t.eval
      rw [if_neg (by omega), if_pos rfl]
  | succ i =>
      show (if i + 1 < 0 then ρ (i + 1) else if i + 1 = 0 then t.eval
        else ρ (i + 1 - 1)) = ρ i
      rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

-- ============================================================================
-- Section 2: the codable kernel calculus
-- ============================================================================

/-- **The codable kernel**: finite proof trees over de Bruijn
    formulas — every node is first-order data. -/
inductive DKProof : DFormula → Type where
  | ident (A : DFormula) : DKProof (.imp A A)
  | k (A B : DFormula) : DKProof (.imp A (.imp B A))
  | s (A B C : DFormula) :
      DKProof (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | dn (A : DFormula) : DKProof (.imp (.neg (.neg A)) A)
  | dn_intro (A : DFormula) : DKProof (.imp A (.neg (.neg A)))
  | contra (A B : DFormula) :
      DKProof (.imp A B) → DKProof (.imp (.neg B) (.neg A))
  | mp (A B : DFormula) : DKProof (.imp A B) → DKProof A → DKProof B
  | eq_refl (t : PATerm) : DKProof (.eq t t)
  | eq_symm_imp (s t : PATerm) : DKProof (.imp (.eq s t) (.eq t s))
  | eq_trans_imp (r s t : PATerm) :
      DKProof (.imp (.eq r s) (.imp (.eq s t) (.eq r t)))
  | cong_succ_imp (s t : PATerm) :
      DKProof (.imp (.eq s t) (.eq (.succ s) (.succ t)))
  | cong_add_left_imp (s t u : PATerm) :
      DKProof (.imp (.eq s t) (.eq (.add s u) (.add t u)))
  | cong_add_right_imp (u s t : PATerm) :
      DKProof (.imp (.eq s t) (.eq (.add u s) (.add u t)))
  | cong_mul_left_imp (s t u : PATerm) :
      DKProof (.imp (.eq s t) (.eq (.mul s u) (.mul t u)))
  | cong_mul_right_imp (u s t : PATerm) :
      DKProof (.imp (.eq s t) (.eq (.mul u s) (.mul u t)))
  | exi (A : DFormula) (n : Nat) :
      DKProof (A.inst (PATerm.numeral n)) → DKProof (.ex A)
  | p_zero_ne_succ (t : PATerm) : DKProof (.neg (.eq .zero (.succ t)))
  | p_succ_inj (s t : PATerm) :
      DKProof (.imp (.eq (.succ s) (.succ t)) (.eq s t))
  | p_add_zero (t : PATerm) : DKProof (.eq (.add t .zero) t)
  | p_add_succ (s t : PATerm) :
      DKProof (.eq (.add s (.succ t)) (.succ (.add s t)))
  | p_mul_zero (t : PATerm) : DKProof (.eq (.mul t .zero) .zero)
  | p_mul_succ (s t : PATerm) :
      DKProof (.eq (.mul s (.succ t)) (.add (.mul s t) s))

def DKProvable (A : DFormula) : Prop := Nonempty (DKProof A)

-- ============================================================================
-- Section 3: soundness and consistency
-- ============================================================================

theorem DKProof_sound : ∀ {A : DFormula}, DKProof A →
    ∀ ρ : Nat → Nat, A.evalE ρ
  | _, .ident _, _ => fun h => h
  | _, .k _ _, _ => fun h _ => h
  | _, .s _ _ _, _ => fun h1 h2 hφ => h1 hφ (h2 hφ)
  | _, .dn _, _ => fun hnn => Classical.byContradiction hnn
  | _, .dn_intro _, _ => fun h hn => hn h
  | _, .contra _ _ p, ρ => fun hnψ hφ => hnψ (DKProof_sound p ρ hφ)
  | _, .mp _ _ p q, ρ => DKProof_sound p ρ (DKProof_sound q ρ)
  | _, .eq_refl _, _ => rfl
  | _, .eq_symm_imp _ _, _ => fun h => h.symm
  | _, .eq_trans_imp _ _ _, _ => fun h1 h2 => h1.trans h2
  | _, .cong_succ_imp s t, ρ => fun h => by
      have h' : s.evalE ρ = t.evalE ρ := h
      show s.evalE ρ + 1 = t.evalE ρ + 1
      omega
  | _, .cong_add_left_imp s t u, ρ => fun h => by
      have h' : s.evalE ρ = t.evalE ρ := h
      show s.evalE ρ + u.evalE ρ = t.evalE ρ + u.evalE ρ
      omega
  | _, .cong_add_right_imp u s t, ρ => fun h => by
      have h' : s.evalE ρ = t.evalE ρ := h
      show u.evalE ρ + s.evalE ρ = u.evalE ρ + t.evalE ρ
      omega
  | _, .cong_mul_left_imp s t u, ρ => fun h => by
      show s.evalE ρ * u.evalE ρ = t.evalE ρ * u.evalE ρ
      rw [show s.evalE ρ = t.evalE ρ from h]
  | _, .cong_mul_right_imp u s t, ρ => fun h => by
      show u.evalE ρ * s.evalE ρ = u.evalE ρ * t.evalE ρ
      rw [show s.evalE ρ = t.evalE ρ from h]
  | _, .exi A n p, ρ => by
      have := (inst_evalE (PATerm.numeral n) (numeral_closed n) A ρ).mp
        (DKProof_sound p ρ)
      exact ⟨(PATerm.numeral n).eval, this⟩
  | _, .p_zero_ne_succ t, ρ => by
      show ¬ ((0 : Nat) = t.evalE ρ + 1)
      omega
  | _, .p_succ_inj s t, ρ => by
      show s.evalE ρ + 1 = t.evalE ρ + 1 → s.evalE ρ = t.evalE ρ
      omega
  | _, .p_add_zero t, ρ => by
      show t.evalE ρ + 0 = t.evalE ρ
      omega
  | _, .p_add_succ s t, ρ => by
      show s.evalE ρ + (t.evalE ρ + 1) = (s.evalE ρ + t.evalE ρ) + 1
      omega
  | _, .p_mul_zero t, ρ => Nat.mul_zero (t.evalE ρ)
  | _, .p_mul_succ s t, ρ => Nat.mul_succ (s.evalE ρ) (t.evalE ρ)

/-- Truth at the empty (all-zero) environment — the canonical
    reading for closed formulas. -/
def DFormula.evalD (A : DFormula) : Prop := A.evalE (fun _ => 0)

theorem DKProvable_sound {A : DFormula} (h : DKProvable A) : A.evalD := by
  rcases h with ⟨p⟩
  exact DKProof_sound p _

/-- The codable kernel is consistent. -/
theorem DKProvable_consistent :
    ¬ DKProvable (.eq .zero (.succ .zero)) := by
  intro h
  have h2 : (0 : Nat) = 0 + 1 := DKProvable_sound h
  omega

-- ============================================================================
-- Section 4: Prop-level closure and the Hilbert toolkit
-- ============================================================================

theorem DKProvable.mp {A B : DFormula}
    (h1 : DKProvable (.imp A B)) (h2 : DKProvable A) : DKProvable B := by
  rcases h1 with ⟨p⟩; rcases h2 with ⟨q⟩
  exact ⟨.mp _ _ p q⟩

theorem DKProvable.contra {A B : DFormula}
    (h : DKProvable (.imp A B)) :
    DKProvable (.imp (.neg B) (.neg A)) := by
  rcases h with ⟨p⟩
  exact ⟨.contra _ _ p⟩

theorem DKProvable.exi (A : DFormula) (n : Nat)
    (h : DKProvable (A.inst (PATerm.numeral n))) : DKProvable (.ex A) := by
  rcases h with ⟨p⟩
  exact ⟨.exi A n p⟩

theorem dkimp_trans {A B C : DFormula}
    (h₁ : DKProvable (.imp A B)) (h₂ : DKProvable (.imp B C)) :
    DKProvable (.imp A C) :=
  DKProvable.mp
    (DKProvable.mp ⟨DKProof.s A B C⟩
      (DKProvable.mp ⟨DKProof.k (.imp B C) A⟩ h₂))
    h₁

theorem dkweaken {A B : DFormula} (h : DKProvable B) :
    DKProvable (.imp A B) :=
  DKProvable.mp ⟨DKProof.k B A⟩ h

/-- Discharge the middle hypothesis of a curried implication by a
    theorem. -/
theorem dk_discharge2 {X Y Z : DFormula}
    (h : DKProvable (.imp X (.imp Y Z))) (hy : DKProvable Y) :
    DKProvable (.imp X Z) :=
  DKProvable.mp (DKProvable.mp ⟨DKProof.s X Y Z⟩ h) (dkweaken hy)

theorem dkefq {A B : DFormula} (h : DKProvable (.neg A)) :
    DKProvable (.imp A B) := by
  have h1 : DKProvable (.imp (.neg B) (.neg A)) :=
    DKProvable.mp ⟨DKProof.k (.neg A) (.neg B)⟩ h
  have h2 : DKProvable (.imp (.neg (.neg A)) (.neg (.neg B))) :=
    DKProvable.contra h1
  exact dkimp_trans (dkimp_trans ⟨DKProof.dn_intro A⟩ h2) ⟨DKProof.dn B⟩

theorem dkneg_imp_intro {A B : DFormula}
    (hA : DKProvable A) (hnB : DKProvable (.neg B)) :
    DKProvable (.neg (.imp A B)) := by
  have h1 : DKProvable (.imp (.imp A B) A) :=
    DKProvable.mp ⟨DKProof.k A (.imp A B)⟩ hA
  have h3 : DKProvable (.imp (.imp A B) B) :=
    DKProvable.mp
      (DKProvable.mp ⟨DKProof.s (.imp A B) A B⟩ ⟨DKProof.ident (.imp A B)⟩)
      h1
  exact DKProvable.mp (DKProvable.contra h3) hnB

-- ============================================================================
-- Section 5: equality reasoning — one `mp` per step, no side
-- conditions (the code-local axiom schemas carry everything)
-- ============================================================================

theorem dkeq_symm {s t : PATerm} (h : DKProvable (.eq s t)) :
    DKProvable (.eq t s) :=
  DKProvable.mp ⟨DKProof.eq_symm_imp s t⟩ h

theorem dkeq_trans {r s t : PATerm}
    (h₁ : DKProvable (.eq r s)) (h₂ : DKProvable (.eq s t)) :
    DKProvable (.eq r t) :=
  DKProvable.mp (DKProvable.mp ⟨DKProof.eq_trans_imp r s t⟩ h₁) h₂

theorem dkcong_succ {s t : PATerm} (h : DKProvable (.eq s t)) :
    DKProvable (.eq (.succ s) (.succ t)) :=
  DKProvable.mp ⟨DKProof.cong_succ_imp s t⟩ h

theorem dkcong_add_left {s t : PATerm} (u : PATerm)
    (h : DKProvable (.eq s t)) :
    DKProvable (.eq (.add s u) (.add t u)) :=
  DKProvable.mp ⟨DKProof.cong_add_left_imp s t u⟩ h

theorem dkcong_add_right (u : PATerm) {s t : PATerm}
    (h : DKProvable (.eq s t)) :
    DKProvable (.eq (.add u s) (.add u t)) :=
  DKProvable.mp ⟨DKProof.cong_add_right_imp u s t⟩ h

theorem dkcong_mul_left {s t : PATerm} (u : PATerm)
    (h : DKProvable (.eq s t)) :
    DKProvable (.eq (.mul s u) (.mul t u)) :=
  DKProvable.mp ⟨DKProof.cong_mul_left_imp s t u⟩ h

theorem dkcong_mul_right (u : PATerm) {s t : PATerm}
    (h : DKProvable (.eq s t)) :
    DKProvable (.eq (.mul u s) (.mul u t)) :=
  DKProvable.mp ⟨DKProof.cong_mul_right_imp u s t⟩ h

-- ============================================================================
-- Section 6: numeral completeness in the codable kernel
-- ============================================================================

theorem dkadd_numerals : ∀ m n : Nat,
    DKProvable (.eq (.add (PATerm.numeral m) (PATerm.numeral n))
      (PATerm.numeral (m + n)))
  | m, 0 => ⟨DKProof.p_add_zero (PATerm.numeral m)⟩
  | m, n + 1 =>
      dkeq_trans
        ⟨DKProof.p_add_succ (PATerm.numeral m) (PATerm.numeral n)⟩
        (dkcong_succ (dkadd_numerals m n))

theorem dkmul_numerals : ∀ m n : Nat,
    DKProvable (.eq (.mul (PATerm.numeral m) (PATerm.numeral n))
      (PATerm.numeral (m * n)))
  | m, 0 => ⟨DKProof.p_mul_zero (PATerm.numeral m)⟩
  | m, n + 1 =>
      dkeq_trans
        ⟨DKProof.p_mul_succ (PATerm.numeral m) (PATerm.numeral n)⟩
        (dkeq_trans
          (dkcong_add_left (PATerm.numeral m) (dkmul_numerals m n))
          (dkadd_numerals (m * n) m))

theorem dknumeral_ne : ∀ m n : Nat, m ≠ n →
    DKProvable (.neg (.eq (PATerm.numeral m) (PATerm.numeral n)))
  | 0, 0, h => absurd rfl h
  | 0, n + 1, _ => ⟨DKProof.p_zero_ne_succ (PATerm.numeral n)⟩
  | m + 1, 0, _ => by
      have h0 : DKProvable (.neg (.eq .zero (.succ (PATerm.numeral m)))) :=
        ⟨DKProof.p_zero_ne_succ (PATerm.numeral m)⟩
      have hsym : DKProvable (.imp (.eq (.succ (PATerm.numeral m)) .zero)
          (.eq .zero (.succ (PATerm.numeral m)))) :=
        ⟨DKProof.eq_symm_imp (.succ (PATerm.numeral m)) .zero⟩
      exact DKProvable.mp (DKProvable.contra hsym) h0
  | m + 1, n + 1, h => by
      have ih := dknumeral_ne m n (fun e => h (by rw [e]))
      have hinj : DKProvable (.imp
          (.eq (.succ (PATerm.numeral m)) (.succ (PATerm.numeral n)))
          (.eq (PATerm.numeral m) (PATerm.numeral n))) :=
        ⟨DKProof.p_succ_inj (PATerm.numeral m) (PATerm.numeral n)⟩
      exact DKProvable.mp (DKProvable.contra hinj) ih

theorem dkeval_closed : ∀ (t : PATerm), t.Closed →
    DKProvable (.eq t (PATerm.numeral t.eval))
  | .var _, h => h.elim
  | .zero, _ => ⟨DKProof.eq_refl .zero⟩
  | .succ t, h => dkcong_succ (dkeval_closed t h)
  | .add s t, h =>
      dkeq_trans (dkcong_add_left t (dkeval_closed s h.1))
        (dkeq_trans
          (dkcong_add_right (PATerm.numeral s.eval) (dkeval_closed t h.2))
          (dkadd_numerals s.eval t.eval))
  | .mul s t, h =>
      dkeq_trans (dkcong_mul_left t (dkeval_closed s h.1))
        (dkeq_trans
          (dkcong_mul_right (PATerm.numeral s.eval) (dkeval_closed t h.2))
          (dkmul_numerals s.eval t.eval))

-- ============================================================================
-- Section 7: QF completeness
-- ============================================================================

/-- Closed quantifier-free de Bruijn formulas. -/
def DQFClosed : DFormula → Prop
  | .eq s t => s.Closed ∧ t.Closed
  | .imp A B => DQFClosed A ∧ DQFClosed B
  | .neg A => DQFClosed A
  | .all _ => False
  | .ex _ => False

/-- Refuting a closed false equation — the numeral separation
    transported by a derived implication chain (no Leibniz rule
    needed). -/
theorem dkneg_eq_closed {s t : PATerm} (hs : s.Closed) (ht : t.Closed)
    (hne : s.eval ≠ t.eval) :
    DKProvable (.neg (.eq s t)) := by
  have e2 := dkeval_closed t ht
  have hnum := dknumeral_ne s.eval t.eval hne
  have h1 : DKProvable (.eq (PATerm.numeral s.eval) s) :=
    dkeq_symm (dkeval_closed s hs)
  have h2 : DKProvable (.imp (.eq s t) (.eq (PATerm.numeral s.eval) t)) :=
    DKProvable.mp ⟨DKProof.eq_trans_imp (PATerm.numeral s.eval) s t⟩ h1
  have h4 : DKProvable (.imp (.eq (PATerm.numeral s.eval) t)
      (.eq (PATerm.numeral s.eval) (PATerm.numeral t.eval))) :=
    dk_discharge2
      ⟨DKProof.eq_trans_imp (PATerm.numeral s.eval) t (PATerm.numeral t.eval)⟩
      e2
  exact DKProvable.mp (DKProvable.contra (dkimp_trans h2 h4)) hnum

/-- Closed QF evaluation is environment-independent. -/
theorem dqf_evalE_ext : ∀ (A : DFormula), DQFClosed A →
    ∀ ρ ρ' : Nat → Nat, (A.evalE ρ ↔ A.evalE ρ')
  | .eq s t, ⟨hs, ht⟩, ρ, ρ' => by
      show s.evalE ρ = t.evalE ρ ↔ s.evalE ρ' = t.evalE ρ'
      rw [closed_evalE s hs ρ, closed_evalE t ht ρ,
        closed_evalE s hs ρ', closed_evalE t ht ρ']
  | .imp A B, ⟨hA, hB⟩, ρ, ρ' => by
      show (A.evalE ρ → B.evalE ρ) ↔ (A.evalE ρ' → B.evalE ρ')
      rw [dqf_evalE_ext A hA ρ ρ', dqf_evalE_ext B hB ρ ρ']
  | .neg A, hA, ρ, ρ' => by
      show (¬ A.evalE ρ) ↔ (¬ A.evalE ρ')
      rw [dqf_evalE_ext A hA ρ ρ']
  | .all _, h, _, _ => h.elim
  | .ex _, h, _, _ => h.elim

/-- ⭐ **The codable kernel decides every closed quantifier-free
    formula.** -/
theorem dkqf_complete : ∀ (A : DFormula), DQFClosed A →
    (A.evalD → DKProvable A) ∧ (¬ A.evalD → DKProvable (.neg A))
  | .eq s t, ⟨hs, ht⟩ => by
      constructor
      · intro h
        have hv : s.eval = t.eval := by
          have : s.evalE (fun _ => 0) = t.evalE (fun _ => 0) := h
          rw [closed_evalE s hs, closed_evalE t ht] at this
          exact this
        have e1 : DKProvable (.eq s (PATerm.numeral t.eval)) := by
          have := dkeval_closed s hs
          rw [hv] at this
          exact this
        exact dkeq_trans e1 (dkeq_symm (dkeval_closed t ht))
      · intro h
        apply dkneg_eq_closed hs ht
        intro hv
        apply h
        show s.evalE (fun _ => 0) = t.evalE (fun _ => 0)
        rw [closed_evalE s hs, closed_evalE t ht]
        exact hv
  | .imp A B, ⟨hA, hB⟩ => by
      have ihA := dkqf_complete A hA
      have ihB := dkqf_complete B hB
      constructor
      · intro h
        rcases Classical.em A.evalD with hAe | hAe
        · exact dkweaken (ihB.1 (h hAe))
        · exact dkefq (ihA.2 hAe)
      · intro h
        have hAe : A.evalD :=
          Classical.byContradiction (fun hnA => h (fun ha => absurd ha hnA))
        have hnB : ¬ B.evalD := fun hb => h (fun _ => hb)
        exact dkneg_imp_intro (ihA.1 hAe) (ihB.2 hnB)
  | .neg A, hA => by
      have ihA := dkqf_complete A hA
      constructor
      · intro h
        exact ihA.2 h
      · intro h
        have hAe : A.evalD := Classical.byContradiction h
        exact DKProvable.mp ⟨DKProof.dn_intro A⟩ (ihA.1 hAe)
  | .all _, h => h.elim
  | .ex _, h => h.elim

theorem dkqf_decides (A : DFormula) (h : DQFClosed A) :
    DKProvable A ∨ DKProvable (.neg A) := by
  rcases Classical.em A.evalD with he | he
  · exact Or.inl ((dkqf_complete A h).1 he)
  · exact Or.inr ((dkqf_complete A h).2 he)

-- ============================================================================
-- Section 8: ⭐⭐ Σ₁-completeness of the codable kernel
-- ============================================================================

/-- ⭐⭐ **Σ₁-completeness of the codable kernel**: a true closed
    existential with quantifier-free instances has a finite,
    first-order-data proof tree. -/
theorem dksigma1_complete (A : DFormula)
    (hqf : ∀ n, DQFClosed (A.inst (PATerm.numeral n)))
    (h : ∃ n, (A.inst (PATerm.numeral n)).evalD) :
    DKProvable (.ex A) := by
  rcases h with ⟨n, hn⟩
  exact DKProvable.exi A n ((dkqf_complete _ (hqf n)).1 hn)

/-- The codable kernel's Σ₁ theorems are exactly the true ones. -/
theorem dksigma1_iff (A : DFormula)
    (hqf : ∀ n, DQFClosed (A.inst (PATerm.numeral n))) :
    DKProvable (.ex A) ↔ ∃ n, (A.inst (PATerm.numeral n)).evalD := by
  constructor
  · intro h
    have := DKProvable_sound h
    rcases this with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply (inst_evalE (PATerm.numeral n) (numeral_closed n) A _).mpr
    rw [PATerm.numeral_eval n]
    exact hn
  · exact dksigma1_complete A hqf

end PNP.Meta.PA
