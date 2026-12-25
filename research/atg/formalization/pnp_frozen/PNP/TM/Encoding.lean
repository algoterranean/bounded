import PNP.TM.Machine

/-!
# TM Encoding: Gödel Numbering for Turing Machines

This file defines a concrete encoding of TMs as natural numbers and
states the key round-trip axiom. The encoding is used by the s-m-n
theorem (`SMN.lean`) and thereby Kleene's fixed-point theorem.

## Encoding

- `Symbol`:       zero→0, one→1, blank→2
- `Direction`:    left→0, right→1, stay→2
- `HaltState`:    accept→0, reject→1
- `MachineState`: running⟨i,_⟩→i, halted accept→n, halted reject→n+1
- `Transition`:   `stateCode * 9 + writeCode * 3 + moveCode`
- `TM n`:         `pairCode n (pairCode start (listCode table))`
                  where `table` is the flat list of n*3 transition codes.
-/

namespace PNP.TM.Encoding

open PNP.TM

-- ============================================================================
-- Section 1: Cantor Pairing Function
-- ============================================================================

/-- Triangle numbers: `tri n = 0 + 1 + … + n`. Inductive to avoid division. -/
def tri : Nat → Nat
  | 0     => 0
  | n + 1 => tri n + (n + 1)

/-- `tri` is monotone. -/
private theorem tri_mono {s t : Nat} (h : s ≤ t) : tri s ≤ tri t := by
  induction h with
  | refl  => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (by simp only [tri]; omega)

/-- Consecutive triangular numbers: each interval `[tri n, tri (n+1))` has
    exactly `n+1` elements.  Used to show the diagonal-strip intervals are disjoint. -/
private theorem tri_lt_succ (n : Nat) : tri n + n < tri (n + 1) := by
  simp only [tri]; omega

/-- **Cantor pairing**: a bijection ℕ×ℕ → ℕ. -/
def pairCode (a b : Nat) : Nat := tri (a + b) + a

/-- `pairCode` in terms of `tri` (definitional; exposed for downstream
    step-count / padding arguments that compute the prepend length). -/
theorem pairCode_eq_tri (a b : Nat) : pairCode a b = tri (a + b) + a := rfl

/-- `pairCode a b` falls strictly before the next triangular strip. -/
private theorem pairCode_lt_tri_succ (a b : Nat) :
    pairCode a b < tri (a + b + 1) := by
  simp only [pairCode, tri]; omega

/-- `pairCode` is injective: equal codes imply equal components. -/
theorem pairCode_inj {a b c d : Nat} (h : pairCode a b = pairCode c d) :
    a = c ∧ b = d := by
  simp only [pairCode] at h
  -- Step 1: the diagonal sums must agree.
  have hsum : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hlt | heq | hlt
    · -- a+b < c+d  ⟹  pairCode a b < pairCode c d, contradicting h
      have h1 : tri (a + b) + a < tri (a + b + 1)  := pairCode_lt_tri_succ a b
      have h2 : tri (a + b + 1) ≤ tri (c + d)      := tri_mono (by omega)
      omega
    · exact heq
    · -- c+d < a+b  (symmetric)
      have h1 : tri (c + d) + c < tri (c + d + 1)  := pairCode_lt_tri_succ c d
      have h2 : tri (c + d + 1) ≤ tri (a + b)      := tri_mono (by omega)
      omega
  -- Step 2: equal diagonal sums → equal first components → equal second.
  have htri : tri (a + b) = tri (c + d) := by rw [hsum]
  exact ⟨by omega, by omega⟩

-- ============================================================================
-- Section 1.5: Cantor Un-pairing (computable inverse of `pairCode`)
-- ============================================================================

/-- Triangular-root search: the largest `w` with `tri w ≤ p`, searching upward
    from a candidate `w`. Sqrt-free; terminates because `p - tri w` strictly
    decreases at each step. -/
def triRootFrom (p w : Nat) : Nat :=
  if tri (w + 1) ≤ p then triRootFrom p (w + 1) else w
termination_by p - tri w
decreasing_by
  have h1 : tri w < tri (w + 1) := by simp only [tri]; omega
  omega

/-- The triangular root of `p`: the largest `w` with `tri w ≤ p`. -/
def triRoot (p : Nat) : Nat := triRootFrom p 0

/-- Spec helper: `fuel` bounds the number of upward steps `p - tri w`. -/
private theorem triRootFrom_spec_aux (p : Nat) :
    ∀ (fuel w : Nat), tri w ≤ p → p - tri w ≤ fuel →
      tri (triRootFrom p w) ≤ p ∧ p < tri (triRootFrom p w + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w hw hf
    have hlt : tri w < tri (w + 1) := by simp only [tri]; omega
    rw [triRootFrom.eq_def, if_neg (by omega : ¬ tri (w + 1) ≤ p)]
    exact ⟨hw, by omega⟩
  | succ fuel ih =>
    intro w hw hf
    rw [triRootFrom.eq_def]
    by_cases hc : tri (w + 1) ≤ p
    · rw [if_pos hc]
      have hlt : tri w < tri (w + 1) := by simp only [tri]; omega
      exact ih (w + 1) hc (by omega)
    · rw [if_neg hc]
      exact ⟨hw, Nat.lt_of_not_le hc⟩

/-- Spec for the upward search: from any candidate `w` with `tri w ≤ p`, the
    result `r := triRootFrom p w` satisfies `tri r ≤ p < tri (r+1)`. -/
theorem triRootFrom_spec (p w : Nat) (hw : tri w ≤ p) :
    tri (triRootFrom p w) ≤ p ∧ p < tri (triRootFrom p w + 1) :=
  triRootFrom_spec_aux p (p - tri w) w hw (Nat.le_refl _)

/-- The triangular root brackets `p`: `tri (triRoot p) ≤ p < tri (triRoot p + 1)`. -/
theorem triRoot_spec (p : Nat) :
    tri (triRoot p) ≤ p ∧ p < tri (triRoot p + 1) :=
  triRootFrom_spec p 0 (Nat.zero_le p)

/-- The triangular interval bracketing `p` is unique: if `tri w ≤ p < tri (w+1)`
    then `triRoot p = w`. -/
theorem triRoot_unique {p w : Nat} (h1 : tri w ≤ p) (h2 : p < tri (w + 1)) :
    triRoot p = w := by
  obtain ⟨hr1, hr2⟩ := triRoot_spec p
  rcases Nat.lt_trichotomy (triRoot p) w with hlt | heq | hgt
  · exact absurd (tri_mono (show triRoot p + 1 ≤ w by omega)) (by omega)
  · exact heq
  · exact absurd (tri_mono (show w + 1 ≤ triRoot p by omega)) (by omega)

/-- **Cantor un-pairing**: computable inverse of `pairCode`. -/
def unpairCode (p : Nat) : Nat × Nat :=
  (p - tri (triRoot p), triRoot p - (p - tri (triRoot p)))

/-- `unpairCode` inverts `pairCode`. -/
theorem unpairCode_pairCode (a b : Nat) : unpairCode (pairCode a b) = (a, b) := by
  have hroot : triRoot (pairCode a b) = a + b :=
    triRoot_unique (by simp only [pairCode]; omega) (pairCode_lt_tri_succ a b)
  simp only [unpairCode, hroot, Prod.mk.injEq]
  simp only [pairCode]
  omega

@[simp] theorem unpairCode_pairCode_fst (a b : Nat) : (unpairCode (pairCode a b)).1 = a := by
  rw [unpairCode_pairCode]

@[simp] theorem unpairCode_pairCode_snd (a b : Nat) : (unpairCode (pairCode a b)).2 = b := by
  rw [unpairCode_pairCode]

-- ============================================================================
-- Section 2: List Encoding
-- ============================================================================

/-- Encode a list of Nats as a Nat (0 represents the empty list). -/
def listCode : List Nat → Nat
  | []     => 0
  | a :: l => pairCode (a + 1) (listCode l)

theorem listCode_nil : listCode [] = 0 := rfl
theorem listCode_cons (a : Nat) (l : List Nat) :
    listCode (a :: l) = pairCode (a + 1) (listCode l) := rfl

/-- `listCode` never returns 0 for nonempty lists.
    (Since `pairCode (a+1) k ≥ a+1 ≥ 1`.) -/
theorem listCode_pos {a : Nat} {l : List Nat} :
    0 < listCode (a :: l) := by
  simp only [listCode, pairCode]
  omega

/-- `listCode` is injective. -/
theorem listCode_inj {l₁ l₂ : List Nat} (h : listCode l₁ = listCode l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil  => rfl
    | cons a l => exact absurd h.symm (Nat.pos_iff_ne_zero.mp listCode_pos)
  | cons a l₁ ih =>
    cases l₂ with
    | nil => exact absurd h (Nat.pos_iff_ne_zero.mp listCode_pos)
    | cons b l₂ =>
      simp only [listCode] at h
      have ⟨ha, hl⟩ := pairCode_inj h
      rw [show a = b from by omega, ih hl]

-- ============================================================================
-- Section 2.5: List Decoding (computable inverse of `listCode`)
-- ============================================================================

/-- `pairCode (a+1) k` strictly dominates its second component `k`. -/
private theorem succ_le_pairCode (a k : Nat) : k + 1 ≤ pairCode (a + 1) k := by
  have h1 : tri (k + 1) ≤ tri (a + 1 + k) := tri_mono (by omega)
  have h2 : k + 1 ≤ tri (k + 1) := by simp only [tri]; omega
  simp only [pairCode]; omega

/-- A list is no longer than its code (each cons strictly grows the code). -/
theorem length_le_listCode (l : List Nat) : l.length ≤ listCode l := by
  induction l with
  | nil => simp [listCode]
  | cons a t ih =>
    have h := succ_le_pairCode a (listCode t)
    simp only [listCode, List.length_cons]
    omega

/-- Fuel-bounded list decoder. The fuel bounds the recursion depth; with
    `fuel = p` it always suffices for valid codes (`length l ≤ listCode l`). -/
def listDecodeFuel : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, p + 1 =>
      ((unpairCode (p + 1)).1 - 1) :: listDecodeFuel fuel (unpairCode (p + 1)).2

/-- Computable inverse of `listCode`. -/
def listDecode (p : Nat) : List Nat := listDecodeFuel p p

/-- The fuel-bounded decoder inverts `listCode` once the fuel covers the length. -/
theorem listDecodeFuel_listCode (l : List Nat) :
    ∀ fuel, l.length ≤ fuel → listDecodeFuel fuel (listCode l) = l := by
  induction l with
  | nil =>
    intro fuel _
    cases fuel <;> rfl
  | cons a t ih =>
    intro fuel hfuel
    obtain ⟨f, hf⟩ : ∃ f, fuel = f + 1 := by
      cases fuel with
      | zero => simp only [List.length_cons] at hfuel; omega
      | succ f => exact ⟨f, rfl⟩
    subst hf
    have hpos : 0 < pairCode (a + 1) (listCode t) := by
      have := succ_le_pairCode a (listCode t); omega
    obtain ⟨p, hp⟩ : ∃ p, pairCode (a + 1) (listCode t) = p + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    show listDecodeFuel (f + 1) (listCode (a :: t)) = a :: t
    rw [show listCode (a :: t) = p + 1 from by rw [listCode_cons, hp]]
    show ((unpairCode (p + 1)).1 - 1) :: listDecodeFuel f (unpairCode (p + 1)).2 = a :: t
    have hup1 : (unpairCode (p + 1)).1 = a + 1 := by rw [← hp, unpairCode_pairCode]
    have hup2 : (unpairCode (p + 1)).2 = listCode t := by rw [← hp, unpairCode_pairCode]
    rw [hup1, hup2, ih f (by simp only [List.length_cons] at hfuel; omega)]
    simp

/-- `listDecode` inverts `listCode`. -/
theorem listDecode_listCode (l : List Nat) : listDecode (listCode l) = l :=
  listDecodeFuel_listCode l (listCode l) (length_le_listCode l)

-- ============================================================================
-- Section 3: Primitive Encodings
-- ============================================================================

def encodeSymbol : Symbol → Nat
  | Symbol.zero  => 0
  | Symbol.one   => 1
  | Symbol.blank => 2
  | Symbol.mark  => 3

def decodeSymbol : Nat → Option Symbol
  | 0 => some Symbol.zero
  | 1 => some Symbol.one
  | 2 => some Symbol.blank
  | 3 => some Symbol.mark
  | _ => none

theorem encodeSymbol_decode (s : Symbol) :
    decodeSymbol (encodeSymbol s) = some s := by cases s <;> rfl

theorem encodeSymbol_lt (s : Symbol) : encodeSymbol s < 4 := by
  cases s <;> simp [encodeSymbol]

def encodeDir : Direction → Nat
  | Direction.left  => 0
  | Direction.right => 1
  | Direction.stay  => 2

def decodeDir : Nat → Option Direction
  | 0 => some Direction.left
  | 1 => some Direction.right
  | 2 => some Direction.stay
  | _ => none

theorem encodeDir_decode (d : Direction) :
    decodeDir (encodeDir d) = some d := by cases d <;> rfl

theorem encodeDir_lt (d : Direction) : encodeDir d < 3 := by
  cases d <;> simp [encodeDir]

-- ============================================================================
-- Section 4: Encoding MachineState
-- ============================================================================

def encodeMachineState {n : Nat} : MachineState n → Nat
  | MachineState.running q               => q.val
  | MachineState.halted HaltState.accept => n
  | MachineState.halted HaltState.reject => n + 1

def decodeMachineState (n code : Nat) : Option (MachineState n) :=
  if h : code < n then
    some (MachineState.running ⟨code, h⟩)
  else if code = n then
    some (MachineState.halted HaltState.accept)
  else if code = n + 1 then
    some (MachineState.halted HaltState.reject)
  else
    none

theorem encodeMachineState_decode {n : Nat} (s : MachineState n) :
    decodeMachineState n (encodeMachineState s) = some s := by
  cases s with
  | running q =>
    simp only [encodeMachineState, decodeMachineState]
    rw [dif_pos q.isLt]
  | halted h =>
    cases h
    · simp [encodeMachineState, decodeMachineState]
    · simp [encodeMachineState, decodeMachineState]

-- ============================================================================
-- Section 5: Encoding Transitions
-- ============================================================================

def encodeTransition {n : Nat} (t : Transition n) : Nat :=
  encodeMachineState t.nextState * 12 + encodeSymbol t.write * 3 + encodeDir t.move

def decodeTransition (n code : Nat) : Option (Transition n) :=
  let moveCode  := code % 3
  let writeCode := (code / 3) % 4
  let stateCode := code / 12
  match decodeDir moveCode, decodeSymbol writeCode, decodeMachineState n stateCode with
  | some move, some write, some state => some ⟨state, write, move⟩
  | _, _, _ => none

theorem encodeTransition_decode {n : Nat} (t : Transition n) :
    decodeTransition n (encodeTransition t) = some t := by
  simp only [encodeTransition, decodeTransition]
  have hd  := encodeDir_decode t.move
  have hs  := encodeSymbol_decode t.write
  have hst := encodeMachineState_decode t.nextState
  have hd_lt := encodeDir_lt t.move
  have hs_lt := encodeSymbol_lt t.write
  simp only [show (encodeMachineState t.nextState * 12 + encodeSymbol t.write * 3 +
                   encodeDir t.move) % 3 = encodeDir t.move from by omega,
             show (encodeMachineState t.nextState * 12 + encodeSymbol t.write * 3 +
                   encodeDir t.move) / 3 % 4 = encodeSymbol t.write from by omega,
             show (encodeMachineState t.nextState * 12 + encodeSymbol t.write * 3 +
                   encodeDir t.move) / 12 = encodeMachineState t.nextState from by omega,
             hd, hs, hst]

-- ============================================================================
-- Section 6: Transition Table
-- ============================================================================

/-- Enumerate transition codes for a TM: n states × 4 symbols. -/
def transitionCodes {n : Nat} (tm : TM n) : List Nat :=
  (List.range n).flatMap fun i =>
    if h : i < n then
      [encodeTransition (tm.transition ⟨i, h⟩ Symbol.zero),
       encodeTransition (tm.transition ⟨i, h⟩ Symbol.one),
       encodeTransition (tm.transition ⟨i, h⟩ Symbol.blank),
       encodeTransition (tm.transition ⟨i, h⟩ Symbol.mark)]
    else []

private theorem length_flatMap_const {β : Type} (l : List Nat) (k : Nat)
    (f : Nat → List β) (hf : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha : (f a).length = k := hf a (List.mem_cons.mpr (Or.inl rfl))
    have ht : (t.flatMap f).length = t.length * k :=
      ih (fun x hx => hf x (List.mem_cons.mpr (Or.inr hx)))
    omega

theorem transitionCodes_length {n : Nat} (tm : TM n) :
    (transitionCodes tm).length = n * 4 := by
  simp only [transitionCodes]
  have h1 : ((List.range n).flatMap fun i =>
      if h : i < n then
        [encodeTransition (tm.transition ⟨i, h⟩ Symbol.zero),
         encodeTransition (tm.transition ⟨i, h⟩ Symbol.one),
         encodeTransition (tm.transition ⟨i, h⟩ Symbol.blank),
         encodeTransition (tm.transition ⟨i, h⟩ Symbol.mark)]
      else []).length = (List.range n).length * 4 :=
    length_flatMap_const _ _ _ (fun i hi => by
      simp [dif_pos (List.mem_range.mp hi)])
  rw [h1, List.length_range]

-- ============================================================================
-- Section 6.5: Encoding Injectivity Infrastructure
-- ============================================================================

/-- `encodeTransition` is injective: equal codes imply equal transitions. -/
private theorem encodeTransition_inj {n : Nat} {t₁ t₂ : Transition n}
    (h : encodeTransition t₁ = encodeTransition t₂) : t₁ = t₂ :=
  Option.some.inj ((encodeTransition_decode t₁).symm.trans (h ▸ encodeTransition_decode t₂))

/-- For `(List.range n).flatMap` with constant-3 chunks indexed by a bound `m`,
    the element at position `3 * i + j` (for `i < n ≤ m`, `j < 3`) equals
    the `j`-th element of the `i`-th chunk. -/
private theorem flatMap_range_get? {m : Nat}
    (f : ∀ k : Nat, k < m → List Nat)
    (hflen : ∀ k (hk : k < m), (f k hk).length = 4) :
    ∀ (n : Nat) (hn : n ≤ m) (i j : Nat) (hi : i < n) (_ : j < 4),
    ((List.range n).flatMap (fun k => if h : k < m then f k h else []))[4 * i + j]? =
    (f i (Nat.lt_of_lt_of_le hi hn))[j]? := by
  intro n
  induction n with
  | zero => intro _ i _ hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn i j hi hj
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hplen : ((List.range n).flatMap
        (fun k => if h : k < m then f k h else [])).length = 4 * n := by
      have h1 := length_flatMap_const (List.range n) 4
          (fun k => if h : k < m then f k h else [])
          (fun k hk => by
            have hkm : k < m :=
              Nat.lt_of_lt_of_le (List.mem_range.mp hk) (Nat.le_of_succ_le hn)
            simp only [dif_pos hkm]; exact hflen k hkm)
      rw [List.length_range] at h1; omega
    by_cases hlt : i < n
    · -- i < n: element is in the prefix; proof irrelevance closes after rw
      rw [List.getElem?_append_left (by omega)]
      rw [ih (Nat.le_of_succ_le hn) i j hlt hj]
    · -- i = n: element is in the singleton chunk; proof irrelevance closes after rw
      have hin : i = n :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.not_lt.mp hlt)
      rw [List.getElem?_append_right (by omega)]
      rw [show 4 * i + j - ((List.range n).flatMap
          fun k => if h : k < m then f k h else []).length = j from by rw [hplen]; omega]
      rw [dif_pos (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)]
      simp only [hin]

/-- The `i`-th entry (symbol `s`) of `transitionCodes M` is
    `some (encodeTransition (M.transition ⟨i, hi⟩ s))`. -/
private theorem transitionCodes_get? {n : Nat} (M : TM n)
    (i : Nat) (hi : i < n) (s : Symbol) :
    (transitionCodes M)[4 * i + encodeSymbol s]? =
    some (encodeTransition (M.transition ⟨i, hi⟩ s)) := by
  have key := flatMap_range_get?
    (fun k hk => [encodeTransition (M.transition ⟨k, hk⟩ Symbol.zero),
                  encodeTransition (M.transition ⟨k, hk⟩ Symbol.one),
                  encodeTransition (M.transition ⟨k, hk⟩ Symbol.blank),
                  encodeTransition (M.transition ⟨k, hk⟩ Symbol.mark)])
    (fun k _ => by simp)
    n (Nat.le_refl n) i (encodeSymbol s) hi (encodeSymbol_lt s)
  simp only [transitionCodes]
  rw [key, show (⟨i, Nat.lt_of_lt_of_le hi (Nat.le_refl n)⟩ : Fin n) = ⟨i, hi⟩ from
    Fin.ext rfl]
  cases s <;> simp [encodeSymbol]

/-- Equal `transitionCodes` lists imply equal transition functions. -/
private theorem transitionCodes_inj {n : Nat} {M₁ M₂ : TM n}
    (h : transitionCodes M₁ = transitionCodes M₂) : M₁.transition = M₂.transition := by
  funext ⟨i, hi⟩ s
  have h₁ := transitionCodes_get? M₁ i hi s
  have h₂ := transitionCodes_get? M₂ i hi s
  rw [h] at h₁
  exact encodeTransition_inj (Option.some.inj (h₁.symm.trans h₂))

-- ============================================================================
-- Section 7: Full TM Encoding/Decoding
-- ============================================================================

/-- Encode a TM with `n` states as a Nat:
    `pairCode n (pairCode startState (listCode transitionCodes))` -/
def tmCode {n : Nat} (M : TM n) : Nat :=
  pairCode n (pairCode M.start.val (listCode (transitionCodes M)))

/-- Sigma-type encoding. -/
def tmEncode : (Σ n, TM n) → Nat := fun ⟨_, M⟩ => tmCode M

/-- Decode a Nat back to a TM (noncomputable; uses classical choice). -/
noncomputable def tmDecode (code : Nat) : Option (Σ n, TM n) :=
  haveI := Classical.propDecidable (∃ M : Σ n, TM n, tmEncode M = code)
  if h : ∃ M : Σ n, TM n, tmEncode M = code then
    some (Classical.choose h)
  else
    none

/-- `tmEncode` is injective: equal codes imply equal TMs.
    Proved directly from `pairCode_inj`, `listCode_inj`, and `transitionCodes_inj`. -/
private theorem tmEncode_inj' {M₁ M₂ : Σ n, TM n} (h : tmEncode M₁ = tmEncode M₂) :
    M₁ = M₂ := by
  obtain ⟨n₁, tm₁⟩ := M₁
  obtain ⟨n₂, tm₂⟩ := M₂
  simp only [tmEncode, tmCode] at h
  obtain ⟨hn, hinner⟩ := pairCode_inj h
  subst hn
  obtain ⟨hstart, htable⟩ := pairCode_inj hinner
  have htrans : tm₁.transition = tm₂.transition :=
    transitionCodes_inj (listCode_inj htable)
  have hfin : tm₁.start = tm₂.start := Fin.ext hstart
  cases tm₁; cases tm₂; simp_all

/-- Decoding inverts encoding: `tmDecode (tmEncode M) = some M`. -/
theorem tmDecode_tmEncode (M : Σ n, TM n) : tmDecode (tmEncode M) = some M := by
  have h : ∃ N : Σ n, TM n, tmEncode N = tmEncode M := ⟨M, rfl⟩
  unfold tmDecode
  rw [dif_pos h]
  exact congrArg some (tmEncode_inj' (Classical.choose_spec h))

/-- Encoding is injective. -/
theorem tmEncode_inj {M₁ M₂ : Σ n, TM n} (h : tmEncode M₁ = tmEncode M₂) :
    M₁ = M₂ := tmEncode_inj' h

-- ============================================================================
-- Section 8: Computable Decoding (`tmDecode'`)
-- ============================================================================

/-- A fixed default transition (used when a table entry fails to decode). -/
private def defaultTransition (n : Nat) : Transition n :=
  ⟨MachineState.halted HaltState.reject, Symbol.blank, Direction.stay⟩

/-- **Computable** TM decoder: inverts `tmEncode` without `Classical.choice`.
    Returns `none` on codes whose start-state field is out of range; on codes
    that do encode a TM it returns it (`tmDecode'_tmEncode`). Garbage table
    entries decode to `defaultTransition`, so the result is always a total TM. -/
def tmDecode' (code : Nat) : Option (Σ n, TM n) :=
  match unpairCode code with
  | (n, rest) =>
    match unpairCode rest with
    | (startCode, tableCode) =>
      if h : startCode < n then
        some ⟨n, { start := ⟨startCode, h⟩,
                   transition := fun i s =>
                     (decodeTransition n ((listDecode tableCode).getD
                        (4 * i.val + encodeSymbol s) 0)).getD (defaultTransition n) }⟩
      else none

/-- `tmDecode'` inverts `tmEncode` (computable round-trip). -/
theorem tmDecode'_tmEncode (M : Σ n, TM n) : tmDecode' (tmEncode M) = some M := by
  obtain ⟨n, tm⟩ := M
  -- The reconstructed transition table agrees with `tm.transition`.
  have htrans : (fun (i : Fin n) (s : Symbol) =>
        (decodeTransition n ((listDecode (listCode (transitionCodes tm))).getD
            (4 * i.val + encodeSymbol s) 0)).getD (defaultTransition n))
      = tm.transition := by
    funext i s
    rw [listDecode_listCode, List.getD_eq_getElem?_getD,
        transitionCodes_get? tm i.val i.isLt s, Option.getD_some,
        encodeTransition_decode, Option.getD_some]
  show tmDecode' (tmCode tm) = some ⟨n, tm⟩
  have e1 : unpairCode (tmCode tm)
      = (n, pairCode tm.start.val (listCode (transitionCodes tm))) := by
    rw [tmCode]; exact unpairCode_pairCode _ _
  have e2 : unpairCode (pairCode tm.start.val (listCode (transitionCodes tm)))
      = (tm.start.val, listCode (transitionCodes tm)) := unpairCode_pairCode _ _
  unfold tmDecode'
  -- Reduce the scrutinees to literal pairs *before* the matcher unfolds, so that
  -- iota-reduction substitutes the literal `n` into the dependent type positions.
  rw [e1]; dsimp only
  rw [e2]; dsimp only
  rw [dif_pos tm.start.isLt]
  -- Remaining: the reconstructed TM equals `tm` (transition via `htrans`, start defeq).
  rw [htrans]

end PNP.TM.Encoding
