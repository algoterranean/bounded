import Std
import Std.Tactic

/-!
# Paper I: verified mathematical sublemmas, not a formalization of bounded arithmetic

Source: PAPER_I_Trace_Independence_Rev941.tex. All natural numbers here are
Lean's ordinary Nat. In particular these results cannot by themselves show
that V^0 carries out a construction or that its nonstandard models have it.
See PAPER_I_STATUS.md for the exact source-label correspondence and remaining
obligations. No unproved Lean constants are introduced.
-/

namespace PaperI

section Trace
variable {Cfg : Type} (step : Cfg → Cfg) (start : Cfg)

/-- Semantic content of a supplied deterministic prefix; representation
and the actual native code verifier are not encoded here. -/
def Trace (t : Nat) (z : Nat → Cfg) : Prop :=
  z 0 = start ∧ ∀ i, i < t → z (i+1) = step (z i)

theorem trace_unique {a b : Nat} {x y : Nat → Cfg}
    (hx : Trace step start a x) (hy : Trace step start b y) :
    ∀ i, i ≤ a → i ≤ b → x i = y i := by
  intro i
  induction i with
  | zero => exact fun _ _ => hx.1.trans hy.1.symm
  | succ i ih =>
    intro ha hb
    rw [hx.2 i (by omega), hy.2 i (by omega), ih (by omega) (by omega)]

theorem trace_truncate {a b : Nat} {x : Nat → Cfg}
    (hx : Trace step start a x) (hb : b ≤ a) :
    Trace step start b x := ⟨hx.1, fun i hi => hx.2 i (by omega)⟩

/-- Appending precisely one semantic row is enough, not a claim that
arbitrary full traces already exist in a bounded-arithmetic model. -/
def appendRow (t : Nat) (x : Nat → Cfg) (i : Nat) : Cfg :=
  if i = t+1 then step (x t) else x i

theorem trace_extend {t : Nat} {x : Nat → Cfg}
    (hx : Trace step start t x) :
    Trace step start (t+1) (appendRow step t x) := by
  constructor
  · simp [appendRow, hx.1]
  · intro i hi
    by_cases h : i = t
    · subst i
      simp [appendRow]
    · have hit : i < t := by omega
      have h1 : i+1 ≠ t+1 := by omega
      have h2 : i ≠ t+1 := by omega
      simpa [appendRow, h, h1, h2] using hx.2 i hit

def FirstTerminal (terminal : Cfg → Prop) (t : Nat) (x : Nat → Cfg) : Prop :=
  Trace step start t x ∧ 0 < t ∧ terminal (x t) ∧
  ∀ i, i < t → ¬ terminal (x i)

theorem first_terminal_unique {terminal : Cfg → Prop}
    {a b : Nat} {x y : Nat → Cfg}
    (hx : FirstTerminal step start terminal a x)
    (hy : FirstTerminal step start terminal b y) :
    a = b ∧ x a = y b := by
  have hab : a ≤ b := by
    by_cases hn : a ≤ b
    · exact hn
    · have hh := trace_unique step start hx.1 hy.1 b (by omega) (by omega)
      exact False.elim (hx.2.2.2 b (by omega) (hh.symm ▸ hy.2.2.1))
  have hba : b ≤ a := by
    by_cases hn : b ≤ a
    · exact hn
    · have hh := trace_unique step start hx.1 hy.1 a (by omega) (by omega)
      exact False.elim (hy.2.2.2 a (by omega) (hh ▸ hx.2.2.1))
  have he : a = b := by omega
  subst b
  exact ⟨rfl, trace_unique step start hx.1 hy.1 a (by omega) (by omega)⟩
end Trace

section Clock
/-- The paper's ordinary unary-degree capped elapsed-power sequence. -/
def capped (b τ : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => min τ (b * capped b τ d)

theorem min_mul_cap (b τ x : Nat) (hb : 1 ≤ b) :
    min τ (b * min τ x) = min τ (b*x) := by
  by_cases hx : x ≤ τ
  · simp [Nat.min_eq_right hx]
  · have hτx : τ ≤ x := by omega
    have hτb : τ ≤ b*τ := by
      simpa using Nat.mul_le_mul_right τ hb
    have hτbx : τ ≤ b*x := Nat.le_trans hτb (Nat.mul_le_mul_left b hτx)
    simp [Nat.min_eq_left hτx, Nat.min_eq_left hτb, Nat.min_eq_left hτbx]

theorem capped_eq (b τ d : Nat) (hb : 1 ≤ b) (ht : 1 ≤ τ) :
    capped b τ d = min τ (b^d) := by
  induction d with
  | zero => simp [capped, Nat.min_eq_right ht]
  | succ d ih =>
    rw [capped, ih, min_mul_cap b τ _ hb, Nat.pow_succ, Nat.mul_comm]

theorem capped_clock_iff (b τ d : Nat) (hb : 1 ≤ b) (ht : 1 ≤ τ) :
    capped b τ d = τ ↔ τ ≤ b^d := by
  rw [capped_eq b τ d hb ht]
  constructor
  · intro h
    have hm := Nat.min_le_right τ (b^d)
    rw [h] at hm
    exact hm
  · exact Nat.min_eq_left

def ClockCert (b τ d : Nat) (v : Nat → Nat) : Prop :=
  v 0 = 1 ∧ (∀ i, i < d → v (i+1) = min τ (b * v i)) ∧ v d = τ

theorem clock_cert_iff (b τ d : Nat) (hb : 1 ≤ b) (ht : 1 ≤ τ) :
    (∃ v, ClockCert b τ d v) ↔ τ ≤ b^d := by
  constructor
  · rintro ⟨v, h0, hs, hd⟩
    have h : ∀ i, i ≤ d → v i = capped b τ i := by
      intro i
      induction i with
      | zero => intro _; exact h0
      | succ i ih =>
        intro hi
        rw [hs i (by omega), capped, ih (by omega)]
    apply (capped_clock_iff b τ d hb ht).mp
    rw [← h d (by omega), hd]
  · intro h
    exact ⟨capped b τ, rfl, (fun _ _ => rfl),
      (capped_clock_iff b τ d hb ht).mpr h⟩
end Clock

section Appointment
/-- The three ambient boundary alternatives in lem:appointments. -/
def Selected (Y : Nat → Prop) (T t : Nat) : Prop :=
  (t = 0 ∧ ¬Y 0) ∨ (t = T ∧ Y T) ∨
  (1 ≤ t ∧ t ≤ T ∧ Y (t-1) ∧ ¬Y t)

theorem boundary_exists (Y : Nat → Prop) (T : Nat) :
    ∃ t, t ≤ T ∧ Selected Y T t := by
  classical
  induction T with
  | zero =>
    refine ⟨0, by omega, ?_⟩
    by_cases hy : Y 0
    · exact Or.inr (Or.inl ⟨rfl, hy⟩)
    · exact Or.inl ⟨rfl, hy⟩
  | succ T ih =>
    obtain ⟨t, ht, h⟩ := ih
    rcases h with h0 | h1 | h2
    · exact ⟨t, by omega, Or.inl h0⟩
    · by_cases hy : Y (T+1)
      · exact ⟨T+1, by omega, Or.inr (Or.inl ⟨rfl, hy⟩)⟩
      · exact ⟨T+1, by omega, Or.inr (Or.inr ⟨by omega, by omega,
          by simpa using h1.2, hy⟩)⟩
    · exact ⟨t, by omega, Or.inr (Or.inr ⟨h2.1, by omega, h2.2.2⟩)⟩

/-- Local contradiction once actual model prefix availability and an ambient
appointment are present. The agreement hypothesis is needed only for
represented indices; here they are indicated by R, not all natural numbers. -/
theorem appointment_refutation (P Y R : Nat → Prop) (T t : Nat)
    (hsel : Selected Y T t)
    (hzero : R 0) (hfinal : R T) (ht : R t)
    (hpred : ∀ i, R i → 0 < i → R (i-1))
    (hinit : P 0) (hmissing : ¬P T)
    (hsucc : ∀ i, R i → R (i+1) → i < T → P i → P (i+1))
    (hagree : ∀ i, R i → (Y i ↔ P i)) : False := by
  rcases hsel with h0 | h1 | h2
  · exact h0.2 ((hagree 0 hzero).mpr hinit)
  · exact hmissing ((hagree T hfinal).mp h1.2)
  · obtain ⟨hpos, hbound, hyes, hno⟩ := h2
    have hr := hpred t ht (by omega)
    have hp := (hagree (t-1) hr).mp hyes
    have he : t-1+1 = t := by omega
    have hnew : P (t-1+1) := hsucc (t-1) hr (he.symm ▸ ht) (by omega) hp
    exact hno ((hagree t ht).mpr (he ▸ hnew))

/-- Finite appointment schedules are satisfiable by bounded integers. The
candidate predicate at index i may depend on previous choices only. -/
theorem finite_appointments (T : Nat) (Y : List Nat → Nat → Prop) :
    ∀ n, ∃ ts : List Nat, ts.length = n ∧
      (∀ t ∈ ts, t ≤ T) ∧
      (∀ i, i < n → ∃ t, ts[i]? = some t ∧
          Selected (Y (ts.take i)) T t) := by
  intro n
  induction n with
  | zero => exact ⟨[], rfl, by simp, by omega⟩
  | succ n ih =>
    obtain ⟨ts, hlen, hb, hsel⟩ := ih
    obtain ⟨t, ht, hnew⟩ := boundary_exists (Y ts) T
    refine ⟨ts ++ [t], by simp [hlen], ?_, ?_⟩
    · intro a ha
      simp at ha
      rcases ha with ha | ha
      · exact hb a ha
      · simpa [ha] using ht
    · intro i hi
      by_cases hin : i < n
      · obtain ⟨u, hu, hs⟩ := hsel i hin
        refine ⟨u, ?_, ?_⟩
        · rw [List.getElem?_append_left (by omega : i < ts.length)]
          exact hu
        · rwa [List.take_append_of_le_length (by omega : i ≤ ts.length)]
      · have he : i = n := by omega
        subst i
        refine ⟨t, ?_, ?_⟩
        · simp [← hlen]
        · rw [← hlen, List.take_append_of_le_length (by omega), List.take_length]
          exact hnew
end Appointment

section DFA
/-- A genuine chronological DFA run for a relationally supplied transition:
state type is abstract, and the run is only constrained through t. -/
def Run {S : Type} (δ : S → Bool → S) (s : S)
    (word : Nat → Bool) (t : Nat) (H : Nat → S) : Prop :=
  H 0 = s ∧ ∀ i, i < t → H (i+1) = δ (H i) (word i)

def blockWord (a : Nat) (i : Nat) : Bool := decide (a ≤ i)

theorem run_unique {S : Type} {δ : S → Bool → S} {s : S}
    {word : Nat → Bool} {t : Nat} {H K : Nat → S}
    (h : Run δ s word t H) (k : Run δ s word t K) :
    ∀ i, i ≤ t → H i = K i := by
  intro i
  induction i with
  | zero => exact fun _ => h.1.trans k.1.symm
  | succ i ih =>
    intro hi
    rw [h.2 i (by omega), k.2 i (by omega), ih (by omega)]

/-- Exact splice on 0^m1^m after a repeated zero-prefix state. -/
def splice {S : Type} (H : Nat → S) (i d t : Nat) : S :=
  if t ≤ i then H t else H (t+d)

theorem dfa_splice {S : Type} {δ : S → Bool → S} {s : S}
    {m i j : Nat} {H : Nat → S}
    (hi : i < j) (hj : j ≤ m) (heq : H i = H j)
    (h : Run δ s (blockWord m) (2*m) H) :
    Run δ s (blockWord (m-(j-i))) (2*m-(j-i)) (splice H i (j-i)) := by
  constructor
  · simpa [splice] using h.1
  · intro k hk
    by_cases hki : k < i
    · have h1 : k+1 ≤ i := by omega
      have h2 : k ≤ i := by omega
      have h3 : ¬ m ≤ k := by omega
      have h4 : ¬ m-(j-i) ≤ k := by omega
      simp [splice, h1, h2, blockWord, h4]
      simpa [blockWord,h3] using h.2 k (by omega)
    · by_cases hk0 : k = i
      · subst k
        have h1 : ¬ i+1 ≤ i := by omega
        have h2 : i+1+(j-i) = j+1 := by omega
        have h3 : (m-(j-i) ≤ i) ↔ (m ≤ j) := by omega
        simp only [splice, h1, if_false, Nat.le_refl, if_true, h2, heq]
        have hw : blockWord (m-(j-i)) i = blockWord m j := by
          simp [blockWord,h3]
        rw [hw]
        exact h.2 j (by omega)
      · have h1 : ¬ k+1 ≤ i := by omega
        have h2 : ¬ k ≤ i := by omega
        have h3 : k+1+(j-i) = (k+(j-i))+1 := by omega
        have h4 : (m-(j-i) ≤ k) ↔ (m ≤ k+(j-i)) := by omega
        simp only [splice, h1, h2, if_false, h3]
        have hw : blockWord (m-(j-i)) k = blockWord m (k+(j-i)) := by
          simp [blockWord,h4]
        rw [hw]
        exact h.2 (k+(j-i)) (by omega)

theorem splice_terminal {S : Type} (H : Nat → S) {m i j : Nat}
    (hi : i < j) (hj : j ≤ m) :
    splice H i (j-i) (2*m-(j-i)) = H (2*m) := by
  have h : ¬ 2*m-(j-i) ≤ i := by omega
  have h' : 2*m-(j-i)+(j-i) = 2*m := by omega
  simp [splice,h,h']
end DFA

section Horizon
/-- A uniform bound on genuine-error lengths is exactly the negation
of existence for every k of a pair correct through its size^k. -/
def UniformError {Code : Type} (size : Code → Nat) (valid : Code → Prop)
    (err : Code → Nat → Prop) : Prop :=
  ∃ d, ∀ e, valid e → ∃ n, n ≤ (size e)^d ∧ err e n

def CorrectThrough {Code : Type} (err : Code → Nat → Prop)
    (e : Code) (n : Nat) : Prop :=
  ∀ l, l ≤ n → ¬err e l

theorem horizon_standard_duality {Code : Type} (size : Code → Nat)
    (valid : Code → Prop) (err : Code → Nat → Prop) :
    ¬UniformError size valid err ↔
    ∀ d, ∃ e, valid e ∧ CorrectThrough err e ((size e)^d) := by
  classical
  constructor
  · intro h d
    by_cases hn : ∃ e, valid e ∧ CorrectThrough err e ((size e)^d)
    · exact hn
    · exfalso
      apply h
      refine ⟨d, ?_⟩
      intro e he
      by_cases hz : ∃ n, n ≤ (size e)^d ∧ err e n
      · exact hz
      · exact False.elim (hn ⟨e, he, fun l hl hel => hz ⟨l,hl,hel⟩⟩)
  · intro h ⟨d, hd⟩
    obtain ⟨e,he,hc⟩ := h d
    obtain ⟨n,hn,hen⟩ := hd e he
    exact hc n hn hen
/-- Finitely many exceptional literal codes have a common finite error
bound, provided every valid code really has an error. -/
theorem finite_error_bound {Code : Type} (valid : Code → Prop)
    (err : Code → Nat → Prop)
    (hex : ∀ e, valid e → ∃ n, err e n) (codes : List Code) :
    ∃ B, ∀ e ∈ codes, valid e → ∃ n, n ≤ B ∧ err e n := by
  classical
  induction codes with
  | nil => exact ⟨0, by simp⟩
  | cons c cs ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases hc : valid c
    · obtain ⟨n,hn⟩ := hex c hc
      refine ⟨max B n, ?_⟩
      intro e he hv
      simp only [List.mem_cons] at he
      rcases he with he | he
      · subst e
        exact ⟨n, by omega, hn⟩
      · obtain ⟨l,hl,hel⟩ := hB e he hv
        exact ⟨l, by omega, hel⟩
    · refine ⟨B, ?_⟩
      intro e he hv
      simp only [List.mem_cons] at he
      rcases he with he | he
      · subst e
        exact False.elim (hc hv)
      · exact hB e he hv

/-- The nontrivial finite-exception step of the horizon criterion:
arbitrarily large codes are good to any given fixed polynomial horizon.
The supplied list hypothesis means finitely many codes at a given size floor. -/
theorem horizon_arbitrarily_large {Code : Type} (size : Code → Nat)
    (valid : Code → Prop) (err : Code → Nat → Prop)
    (hsize : ∀ e, valid e → 2 ≤ size e)
    (hex : ∀ e, valid e → ∃ n, err e n)
    (hfinite : ∀ floor, ∃ codes : List Code, ∀ e, size e ≤ floor → e ∈ codes)
    (hno : ¬UniformError size valid err) :
    ∀ k floor, ∃ e, valid e ∧ floor < size e ∧
      CorrectThrough err e ((size e)^k) := by
  intro k floor
  obtain ⟨cs,hcs⟩ := hfinite floor
  obtain ⟨B,hB⟩ := finite_error_bound valid err hex cs
  let d := max B k
  obtain ⟨e,he,hgood⟩ := (horizon_standard_duality size valid err).mp hno d
  have hlarge : floor < size e := by
    by_cases hs : floor < size e
    · exact hs
    · obtain ⟨n,hn,hen⟩ := hB e (hcs e (by omega)) he
      have hpow : 2^B ≤ (size e)^d :=
        Nat.le_trans (Nat.pow_le_pow_left (hsize e he) B)
          (Nat.pow_le_pow_right (by have := hsize e he; omega) (show B ≤ d by
            unfold d; omega))
      have hBpow : B < 2^B := Nat.lt_two_pow_self
      exact False.elim (hgood n (by omega) hen)
  refine ⟨e,he,hlarge,?_⟩
  intro n hn
  apply hgood n
  exact Nat.le_trans hn
    (Nat.pow_le_pow_right (by have := hsize e he; omega) (show k ≤ d by
      unfold d; omega))
end Horizon

section Grammar
/-- Ordinary derivation-tree lengths for the doubling nonterminals A_i.
The two children are separate derivation proofs, not a shared single node. -/
inductive AParse : Nat → Nat → Prop
  | leaf : AParse 0 1
  | branch {i a b : Nat} : AParse i a → AParse i b → AParse (i+1) (a+b)

inductive GParse (J : Nat) : Nat → Prop
  | startLeaf : GParse J 1
  | startBranch {i a b : Nat} : i < J → AParse i a → AParse i b →
      GParse J (a+b)

theorem aparse_length {i n : Nat} (h : AParse i n) : n = 2^i := by
  induction h with
  | leaf => rfl
  | @branch i a b ha hb ia ib =>
    rw [ia, ib, Nat.pow_succ]
    omega

theorem aparse_complete (i : Nat) : AParse i (2^i) := by
  induction i with
  | zero => exact AParse.leaf
  | succ i ih =>
    have h : 2^(i+1) = 2^i + 2^i := by rw [Nat.pow_succ]; omega
    rw [h]
    exact AParse.branch ih ih

theorem gparse_iff (J n : Nat) :
    GParse J n ↔ ∃ i, i ≤ J ∧ n = 2^i := by
  constructor
  · intro h
    cases h with
    | startLeaf => exact ⟨0, by omega, rfl⟩
    | @startBranch i a b hia ha hb =>
      refine ⟨i+1, by omega, ?_⟩
      rw [aparse_length ha, aparse_length hb, Nat.pow_succ]
      omega
  · rintro ⟨i, hi, rfl⟩
    cases i with
    | zero => exact GParse.startLeaf
    | succ i =>
      have he : 2^(i+1) = 2^i+2^i := by rw [Nat.pow_succ]; omega
      rw [he]
      exact GParse.startBranch (by omega) (aparse_complete i) (aparse_complete i)

theorem gparse_horizon {J n : Nat} (hn : n < 2^(J+1)) :
    GParse J n ↔ ∃ i : Nat, n = 2^i := by
  rw [gparse_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i,hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, hi⟩
    by_cases h : i ≤ J
    · exact h
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show J+1 ≤ i by omega)
      omega

theorem next_power (p : Nat) (hp : 1 ≤ p) :
    ∃ j : Nat, p < 2^j ∧ 2^j ≤ 2*p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hz : p = 0
    · subst p
      exact ⟨1, by decide, by decide⟩
    · obtain ⟨j, hj, hj'⟩ := ih (by omega)
      by_cases h : p+1 < 2^j
      · exact ⟨j, h, by omega⟩
      · have he : 2^j = p+1 := by omega
        refine ⟨j+1, ?_, ?_⟩ <;> rw [Nat.pow_succ, he] <;> omega

theorem no_power_between (j i n : Nat) (hlo : 2^j < n) (hhi : n < 2^(j+1)) :
    n ≠ 2^i := by
  intro he
  by_cases h : i ≤ j
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ i by omega)
    omega

/-- The length-only standard pumping contradiction, independent of any cut. -/
theorem power_language_no_once_pump (p : Nat) (hp : 1 ≤ p) :
    ∃ n, (∃ j : Nat, n = 2^j) ∧ p < n ∧
      ∀ d, 0 < d → d ≤ p → ¬∃ i : Nat, n+d = 2^i := by
  obtain ⟨j, hj, _⟩ := next_power p hp
  refine ⟨2^j, ⟨j,rfl⟩, hj, ?_⟩
  intro d hd hd' ⟨i,he⟩
  apply no_power_between j i (2^j+d) (by omega) _ he
  rw [Nat.pow_succ]
  omega

/-- Cut abstraction for the difficult direction of thm:pump. R describes
which unary lengths are available, with elementary downward/doubling closure.
The pumping premise is just the length consequence of the paper's once-pumped
assertion on G_J. This is not an internal derivation in V^0. -/
def VisiblePump (R : Nat → Prop) : Prop :=
  ∀ J, ∃ p, R p ∧ 1 ≤ p ∧
    ∀ n, R n → p < n → GParse J n →
      ∃ d, 0 < d ∧ d ≤ p ∧ GParse J (n+d)

theorem visible_pump_forces_exponentiation (R : Nat → Prop)
    (hDown : ∀ a b, R b → a ≤ b → R a)
    (hDouble : ∀ a, R a → R (2*a))
    (hpump : VisiblePump R) :
    ∀ J, R (2^J) := by
  intro J
  obtain ⟨p,hp,hpos,hn⟩ := hpump J
  obtain ⟨j,hj,hbound⟩ := next_power p hpos
  have hr : R (2^j) := hDown _ _ (hDouble p hp) hbound
  by_cases h : J ≤ j
  · exact hDown _ _ hr (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  · exfalso
    have hparse : GParse J (2^j) := (gparse_iff J (2^j)).mpr ⟨j,by omega,rfl⟩
    obtain ⟨d,hd,hd',hpar⟩ := hn (2^j) hr hj hparse
    obtain ⟨i,_,hi⟩ := (gparse_iff J (2^j+d)).mp hpar
    apply no_power_between j i (2^j+d) (by omega) _ hi
    rw [Nat.pow_succ]
    omega
end Grammar

section DFAReversal
def CorrectRun {S : Type} (δ : S → Bool → S) (s : S)
    (accept : S → Prop) (a b : Nat) (H : Nat → S) : Prop :=
  Run δ s (blockWord a) (a+b) H ∧ (accept (H (a+b)) ↔ a=b)

def FiniteCorrect {S : Type} (δ : S → Bool → S) (s : S)
    (accept : S → Prop) (m : Nat) : Prop :=
  ∀ a b, a ≤ m → b ≤ m → ∃ H, CorrectRun δ s accept a b H

/-- thm:revdfa, the PHP-to-negative direction at the semantic run level.
The collision is the exact ordinary finite-row PHP premise. -/
theorem finite_correct_impossible {S : Type} {δ : S → Bool → S} {s : S}
    {accept : S → Prop} {m : Nat}
    (php : ∀ H : Nat → S, ∃ i j, i < j ∧ j ≤ m ∧ H i = H j) :
    ¬FiniteCorrect δ s accept m := by
  intro hc
  obtain ⟨H,hH⟩ := hc m m (by omega) (by omega)
  obtain ⟨i,j,hi,hj,he⟩ := php H
  have hsum : m+m = 2*m := by omega
  have hrun : Run δ s (blockWord m) (2*m) H := hsum ▸ hH.1
  have hacc : accept (H (2*m)) := hsum ▸ (hH.2.mpr rfl)
  have hs := dfa_splice hi hj he hrun
  obtain ⟨K,hK⟩ := hc (m-(j-i)) m (by omega) (by omega)
  have hlen : m-(j-i)+m = 2*m-(j-i) := by omega
  have hKrun : Run δ s (blockWord (m-(j-i))) (2*m-(j-i)) K :=
    hlen ▸ hK.1
  have hval := run_unique hs hKrun (2*m-(j-i)) (by omega)
  have hsp := splice_terminal H hi hj
  rw [hsp] at hval
  have hbad : accept (K (m-(j-i)+m)) := by
    rw [hlen, ← hval]
    exact hacc
  have hwrong := hK.2.mp hbad
  omega

/-- Piecewise actual residue along a promised zero/one word. -/
def residue (m a t : Nat) : Nat :=
  if t ≤ a then t else if t ≤ 2*a then 2*a-t else m+1+2*a-t

def cycleSucc (m r : Nat) : Nat := if r = m then 0 else r+1
def cyclePred (m r : Nat) : Nat := if r = 0 then m else r-1

theorem residue_bound {m a b t : Nat} (ha : a ≤ m) (hb : b ≤ m)
    (_ht : t ≤ a+b) : residue m a t ≤ m := by
  unfold residue
  split <;> rename_i h
  · omega
  · split <;> omega

theorem residue_step {m a b t : Nat} (ha : a ≤ m) (hb : b ≤ m)
    (ht : t < a+b) :
    residue m a (t+1) =
      if blockWord a t then cyclePred m (residue m a t)
      else cycleSucc m (residue m a t) := by
  unfold blockWord residue cyclePred cycleSucc
  simp only [decide_eq_true_eq]
  repeat first | omega | split

theorem residue_final {m a b : Nat} (_ha : a ≤ m) (hb : b ≤ m) :
    residue m a (a+b) = 0 ↔ a=b := by
  unfold residue
  split <;> rename_i h
  · omega
  · split <;> omega

/-- thm:revdfa converse: an indexed one-hot injection gives the literal
cyclic successor/predecessor construction. The left inverse condition on
the proposed embedding is precisely the injectivity resource. -/
def cyclicDFA {S : Type} (m : Nat) (f : Nat → S) (idx : S → Nat)
    (r : S) (bit : Bool) : S :=
  if idx r ≤ m then
    f (if bit then cyclePred m (idx r) else cycleSucc m (idx r))
  else f 0

theorem cyclic_dfa_correct {S : Type} (m : Nat) (f : Nat → S) (idx : S → Nat)
    (hinj : ∀ i, i ≤ m → idx (f i) = i) :
    FiniteCorrect (cyclicDFA m f idx) (f 0) (fun r => r = f 0) m := by
  intro a b ha hb
  refine ⟨fun t => f (residue m a t), ?_, ?_⟩
  · constructor
    · simp [residue]
    · intro t ht
      have hr := residue_bound ha hb (show t ≤ a+b by omega)
      simp only [cyclicDFA, hinj _ hr, hr, if_true]
      rw [residue_step ha hb ht]
  · constructor
    · intro he
      have hr := residue_bound ha hb (show a+b ≤ a+b by omega)
      have hidx := congrArg idx he
      rw [hinj _ hr, hinj 0 (by omega)] at hidx
      exact (residue_final ha hb).mp hidx
    · intro he
      change f (residue m a (a+b)) = f 0
      rw [(residue_final ha hb).mpr he]
end DFAReversal


section ProductDFA
inductive Parser where
  | zeros | ones | invalid
  deriving DecidableEq

def parseBit : Parser → Bool → Parser
  | .zeros, false => .zeros
  | .zeros, true => .ones
  | .ones, false => .invalid
  | .ones, true => .ones
  | .invalid, _ => .invalid

structure Live (S : Type) where
  time : Nat
  balance : Nat
  target : S
  parser : Parser

/-- The manuscript's short-word product transition; index ranges are the
semantic guards. None is the rejecting sink. The live state count of a
literal finite implementation is 3(h+1)^2*k. -/
def productStep {S : Type} (h : Nat) (targetStep : S → Bool → S)
    (X : Nat → Bool) (state : Option (Live S)) (bit : Bool) : Option (Live S) :=
  match state with
  | none => none
  | some c =>
    if c.time < h then some {
      time := c.time+1
      balance := if bit then cyclePred h c.balance else cycleSucc h c.balance
      target := targetStep c.target (X c.time)
      parser := parseBit c.parser bit
    } else none

def productInit {S : Type} (s : S) : Option (Live S) :=
  some {time := 0, balance := 0, target := s, parser := .zeros}

def projectTarget {S : Type} (s : S) : Option (Live S) → S
  | none => s
  | some c => c.target

/-- Extraction from any supplied product history of length at least h.
No target run is assumed. No construction of missing product rows is used. -/
theorem product_prefix_extract {S : Type} {h t : Nat}
    {targetStep : S → Bool → S} {s : S} {X word : Nat → Bool}
    {H : Nat → Option (Live S)}
    (ht : h ≤ t)
    (hr : Run (productStep h targetStep X) (productInit s) word t H) :
    Run targetStep s X h (fun i => projectTarget s (H i)) := by
  have hlive : ∀ i, i ≤ h → ∃ c, H i = some c ∧ c.time = i := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨{time := 0, balance := 0, target := s, parser := .zeros}, hr.1, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨c,hc,hct⟩ := ih (by omega)
      refine ⟨Live.mk (c.time+1)
        (if word i then cyclePred h c.balance else cycleSucc h c.balance)
        (targetStep c.target (X c.time))
        (parseBit c.parser (word i)), ?_, by simp [hct]⟩
      rw [hr.2 i (by omega), hc]
      simp [productStep, hct, (show i < h by omega)]
  constructor
  · simp [hr.1, productInit, projectTarget]
  · intro i hi
    obtain ⟨c,hc,hct⟩ := hlive i (by omega)
    change projectTarget s (H (i+1)) = targetStep (projectTarget s (H i)) (X i)
    rw [hr.2 i (by omega), hc]
    simp [productStep, hct, hi, projectTarget]

/-- Any actual error of the product candidate, known correct on short words,
is long enough to yield the required target prefix. The short-verdict
verification is a separate explicit obligation, not assumed target totality. -/
theorem product_error_extract {S : Type} {h t : Nat}
    {targetStep : S → Bool → S} {s : S} {X word : Nat → Bool}
    {H : Nat → Option (Live S)}
    (hr : Run (productStep h targetStep X) (productInit s) word t H)
    (herror : ¬ t ≤ h) :
    Run targetStep s X h (fun i => projectTarget s (H i)) :=
  product_prefix_extract (by omega) hr
end ProductDFA

section Modular
/-- A full modular prefix in its numerical (rather than one-hot) representation. -/
def ModPrefix (q : Nat) (X : Nat → Nat) (t : Nat) (z : Nat → Nat) : Prop :=
  z 0 = 0 ∧ ∀ i, i < t → z (i+1) = (z i + X i) % q

theorem modular_prefix_init (q : Nat) (X : Nat → Nat) :
    ∃ z, ModPrefix q X 0 z := ⟨fun _ => 0, rfl, by omega⟩

theorem modular_prefix_extend {q t : Nat} {X z : Nat → Nat}
    (hz : ModPrefix q X t z) :
    ∃ w, ModPrefix q X (t+1) w ∧ ∀ i, i ≤ t → w i = z i := by
  let w := fun i => if i = t+1 then (z t + X t) % q else z i
  refine ⟨w, ⟨?_,?_⟩,?_⟩
  · simp [w,hz.1]
  · intro i hi
    by_cases he : i=t
    · subst i
      simp [w]
    · have hlt : i < t := by omega
      have hne : i ≠ t+1 := by omega
      simpa [w, he, hne] using hz.2 i hlt
  · intro i hi
    simp [w,(show i ≠ t+1 by omega)]

/-- Local OR-of-AND residue convolution used at each MFV node:
if child indicators are each one-hot, exactly the modular sum is true. -/
theorem residue_convolution (q a b k : Nat) (_hq : 0 < q)
    (ha : a < q) (hb : b < q) :
    (∃ r s, r < q ∧ s < q ∧ r = a ∧ s = b ∧ (r+s)%q = k) ↔
    (a+b)%q = k := by
  constructor
  · rintro ⟨r,s,_,_,hr,hs,h⟩
    simpa [hr,hs] using h
  · intro h
    exact ⟨a,b,ha,hb,rfl,rfl,h⟩
end Modular


namespace Native

abbrev Bits := List Bool

inductive Kind where
  | search | decision
  deriving DecidableEq, Repr

def tapes : Kind → Nat | .search => 2 | .decision => 5
def fields : Kind → Nat | .search => 6 | .decision => 11
def scans (k : Kind) : Nat := 4 * 3^(tapes k)

theorem search_scans : scans .search = 36 := rfl
theorem decision_scans : scans .decision = 972 := rfl

def mark (w : Bits) : Bits := w ++ [true]
def unmark (w : Bits) : Option Bits :=
  match w.reverse with | true :: rest => some rest.reverse | _ => none

theorem unmark_mark (w : Bits) : unmark (mark w) = some w := by
  simp [unmark, mark]

theorem unmark_exact {w raw : Bits} (h : unmark w = some raw) : w = mark raw := by
  unfold unmark at h
  split at h
  next rest he =>
    have hr : rest.reverse = raw := Option.some.inj h
    have := congrArg List.reverse he
    simp [List.reverse_cons, hr] at this
    exact this
  next => contradiction

theorem empty_marker_invalid : unmark [] = none := rfl

/-- Actual Track A leading unary header, followed by the first zero delimiter. -/
def header : Bits → Option (Nat × Bits)
  | [] => none
  | false :: tail => some (0,tail)
  | true :: tail => (header tail).map fun (q,rest) => (q+1,rest)

theorem header_write (q : Nat) (body : Bits) :
    header (List.replicate q true ++ (false :: body)) = some (q,body) := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ, header, ih]

theorem header_exact {w body : Bits} {q : Nat} (h : header w = some (q,body)) :
    w = List.replicate q true ++ (false :: body) := by
  induction w generalizing q body with
  | nil => contradiction
  | cons bit w ih =>
    cases bit
    · simp [header] at h
      obtain ⟨hq,hb⟩ := h
      simp [← hq, hb]
    · simp only [header] at h
      cases hh : header w with
      | none => simp [hh] at h
      | some p =>
        obtain ⟨r,rest⟩ := p
        simp [hh] at h
        obtain ⟨hq,hb⟩ := h
        rw [ih hh, ← hq, ← hb, List.replicate_succ]
        rfl

def bitNat (b : Bool) : Nat := if b then 1 else 0
def beValue : Bits → Nat
  | [] => 0
  | b::rest => bitNat b * 2^rest.length + beValue rest

def beBits : Nat → Nat → Bits
  | 0,_ => []
  | b+1,x => decide (2^b ≤ x) ::
      beBits b (if 2^b ≤ x then x-2^b else x)

theorem beBits_length (b x : Nat) : (beBits b x).length = b := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih => simp [beBits,ih]

theorem beValue_bound (w : Bits) : beValue w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b tail ih =>
    cases b <;> simp [beValue, bitNat, Nat.pow_succ] <;> omega

theorem beBits_value (b x : Nat) (h : x < 2^b) : beValue (beBits b x) = x := by
  induction b generalizing x with
  | zero => simp at h; simp [beBits,beValue, show x=0 by omega]
  | succ b ih =>
    rw [Nat.pow_succ] at h
    by_cases hx : 2^b ≤ x
    · have hh : x-2^b < 2^b := by omega
      simp [beBits, beValue, hx, bitNat, beBits_length, ih _ hh]
    · have hh : x < 2^b := by omega
      simp [beBits, beValue, hx, bitNat, beBits_length, ih _ hh]

def width (q : Nat) : Nat := (q+1).log2 + 1

theorem width_bound (q : Nat) : q+1 < 2^(width q) :=
  ((Nat.log2_eq_iff (by omega : q+1 ≠ 0)).mp rfl).2

theorem width_lower (q : Nat) : 2^((q+1).log2) ≤ q+1 :=
  ((Nat.log2_eq_iff (by omega : q+1 ≠ 0)).mp rfl).1

/-- All static rank rows, actual binary arrays. The value condition enforces
the specified increment-by-one without overflow; requiring the leading bit on
the last row rules out over-wide encodings. -/
def rankRows (q : Nat) : List Bits :=
  (List.range (q+2)).map (beBits (width q))

def RankOK (q b : Nat) (R : List Bits) : Prop :=
  R.length = q+2 ∧
  (∀ i, i < q+2 → (R.getD i []).length = b ∧ beValue (R.getD i []) = i) ∧
  (R.getD (q+1) []).head? = some true

theorem rankRows_ok (q : Nat) : RankOK q (width q) (rankRows q) := by
  constructor
  · simp [rankRows]
  constructor
  · intro i hi
    have he : (rankRows q).getD i [] = beBits (width q) i := by
      simp [rankRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
    rw [he]
    exact ⟨beBits_length _ _, beBits_value _ _ (by have := width_bound q; omega)⟩
  · have he : (rankRows q).getD (q+1) [] = beBits (width q) (q+1) := by
      simp [rankRows,List.getD_eq_getElem?_getD]
    rw [he]
    simp [width,beBits,width_lower]

theorem rank_forces_width {q b : Nat} {R : List Bits} (h : RankOK q b R) :
    b = width q := by
  obtain ⟨hlen,hrows,htop⟩ := h
  obtain ⟨hb,hv⟩ := hrows (q+1) (by omega)
  cases he : R.getD (q+1) [] with
  | nil => rw [he] at htop; contradiction
  | cons x xs =>
    rw [he] at htop hb hv
    have hx : x=true := Option.some.inj htop
    subst x
    have hb' : xs.length+1=b := hb
    have hlo : 2^xs.length ≤ q+1 := by
      have he' : 2^xs.length + beValue xs = q+1 := by simpa [beValue,bitNat] using hv
      omega
    have hhi : q+1 < 2^(xs.length+1) := by
      have hvb := beValue_bound (true::xs)
      rw [← hv]
      exact hvb
    have hlog : (q+1).log2 = xs.length :=
      (Nat.log2_eq_iff (by omega : q+1 ≠ 0)).mpr ⟨hlo,hhi⟩
    simp [width,hlog,hb'.symm]

structure Row where
  dest : Nat
  actions : List Nat
  deriving DecidableEq, Repr

structure Code where
  q : Nat
  rows : List Row
  deriving DecidableEq, Repr

def rowWidth (k : Kind) (q : Nat) := width q + 2*fields k

def rowFrom (k : Kind) (q : Nat) (body : Bits) (i : Nat) : Row :=
  let start := i*rowWidth k q
  let chunk := (body.drop start).take (rowWidth k q)
  {dest := beValue (chunk.take (width q)),
   actions := (List.range (fields k)).map fun j =>
     beValue ((chunk.drop (width q+2*j)).take 2)}

def rowOK (k : Kind) (q : Nat) (r : Row) : Bool :=
  decide (r.dest ≤ q+1) && decide (r.actions.length = fields k) &&
    r.actions.all (fun a => decide (a<3))

def bodyRows (k : Kind) (q : Nat) (body : Bits) : List Row :=
  (List.range (q*scans k)).map (rowFrom k q body)

def parseRaw (k : Kind) (raw : Bits) : Option Code :=
  match header raw with
  | none => none
  | some (q,body) =>
    let rs := bodyRows k q body
    if q>0 && body.length == q*scans k*rowWidth k q && rs.all (rowOK k q)
    then some ⟨q,rs⟩ else none

def parseMarked (k : Kind) (E : Bits) : Option Code :=
  (unmark E).bind (parseRaw k)

theorem rowFrom_length (k : Kind) (q : Nat) (body : Bits) (i : Nat) :
    (rowFrom k q body i).actions.length = fields k := by simp [rowFrom]

theorem rowOK_iff (k : Kind) (q : Nat) (r : Row) :
    rowOK k q r = true ↔ r.dest ≤ q+1 ∧
      r.actions.length = fields k ∧ ∀ a∈r.actions, a<3 := by
  simp [rowOK,List.all_eq_true,Bool.and_eq_true, and_assoc]

theorem parseRaw_exact {k : Kind} {raw : Bits} {C : Code} :
    parseRaw k raw = some C ↔
      ∃ body, raw = List.replicate C.q true ++ (false :: body) ∧
      C.q>0 ∧ body.length = C.q*scans k*rowWidth k C.q ∧
      C.rows = bodyRows k C.q body ∧
      (∀ r∈C.rows, rowOK k C.q r = true) := by
  constructor
  · intro hp
    unfold parseRaw at hp
    split at hp
    · contradiction
    · rename_i q body hh
      dsimp only at hp
      split at hp
      · rename_i hgood
        have he := Option.some.inj hp
        subst C
        simp [Bool.and_eq_true,List.all_eq_true] at hgood
        exact ⟨body,header_exact hh,hgood.1.1,hgood.1.2,rfl,hgood.2⟩
      · contradiction
  · rintro ⟨body,hr,hq,hlen,hrows,hall⟩
    have hhead : header raw = some (C.q,body) := by rw [hr,header_write]
    unfold parseRaw
    rw [hhead]
    simp [hq,hlen,← hrows,List.all_eq_true]
    exact hall

theorem parseMarked_exact {k : Kind} {E : Bits} {C : Code}
    (hp : parseMarked k E = some C) :
    ∃ body, E = mark (List.replicate C.q true ++ (false :: body)) ∧
      C.q>0 ∧ body.length = C.q*scans k*rowWidth k C.q ∧
      C.rows = bodyRows k C.q body ∧
      (∀ r∈C.rows, rowOK k C.q r = true) := by
  unfold parseMarked at hp
  cases hm : unmark E with
  | none => simp [hm] at hp
  | some raw =>
    have hr : parseRaw k raw = some C := by simpa [hm] using hp
    obtain ⟨body,hraw,hh⟩ := parseRaw_exact.mp hr
    exact ⟨body,(unmark_exact hm).trans (congrArg mark hraw),hh⟩

theorem parseMarked_length {k : Kind} {E : Bits} {C : Code}
    (h : parseMarked k E = some C) :
    E.length = C.q+2+C.q*scans k*rowWidth k C.q := by
  obtain ⟨body,he,_,hlen,_,_⟩ := parseMarked_exact h
  rw [he]
  simp [mark,hlen]
  omega

theorem parseMarked_rows {k : Kind} {E : Bits} {C : Code}
    (h : parseMarked k E = some C) :
    C.rows.length = C.q*scans k ∧
    ∀ r∈C.rows, r.dest≤C.q+1 ∧ r.actions.length=fields k ∧
      ∀ a∈r.actions, a<3 := by
  obtain ⟨body,_,_,_,hr,hall⟩ := parseMarked_exact h
  exact ⟨by rw [hr]; simp [bodyRows],fun r hm => (rowOK_iff k C.q r).mp (hall r hm)⟩

theorem parseMarked_rank {k : Kind} {E : Bits} {C : Code}
    (_h : parseMarked k E = some C) :
    ∃ R, RankOK C.q (width C.q) R := ⟨rankRows C.q,rankRows_ok C.q⟩

/-- Exact lexicographic scanned-symbol offset:
input digit base 4, then k work digits in base 3. -/
def scanCode (input : Nat) (work : List Nat) : Nat :=
  work.foldl (fun n a => 3*n+a) input

def rowIndex (k : Kind) (state input : Nat) (work : List Nat) : Nat :=
  state*scans k + scanCode input work

theorem scanCode_bound (input : Nat) (work : List Nat)
    (hw : ∀ a∈work,a<3) : scanCode input work < (input+1)*3^work.length := by
  unfold scanCode
  induction work generalizing input with
  | nil => simp
  | cons a tail ih =>
    have ha := hw a (by simp)
    have ht := ih (3*input+a) (fun x hx => hw x (by simp [hx]))
    simp only [List.foldl_cons,List.length_cons,Nat.pow_succ]
    have hmul := Nat.mul_le_mul_right (3^tail.length)
      (show 3*input+a+1 ≤ (input+1)*3 by omega)
    rw [Nat.mul_assoc] at hmul
    rw [Nat.mul_comm 3 (3^tail.length)] at hmul
    exact Nat.lt_of_lt_of_le ht hmul

theorem rowIndex_bound (k : Kind) (q state input : Nat) (work : List Nat)
    (hs : state<q) (hi : input<4) (hl : work.length=tapes k)
    (hw : ∀ a∈work,a<3) : rowIndex k state input work < q*scans k := by
  have hscan := scanCode_bound input work hw
  rw [hl] at hscan
  have hu := Nat.mul_le_mul_right (3^(tapes k)) (show input+1≤4 by omega)
  have hlt : scanCode input work < scans k := Nat.lt_of_lt_of_le hscan hu
  have hq := Nat.mul_le_mul_right (scans k) (show state+1≤q by omega)
  rw [Nat.add_mul,Nat.one_mul] at hq
  unfold rowIndex
  omega

end Native


namespace Native

structure Config where
  state : Nat
  inputHead : Nat
  workHeads : List Nat
  workCells : List (List Nat)
  output : Bits
  deriving DecidableEq, Repr

def codeQ : Option Code → Nat | none => 1 | some C => C.q

def initial (k : Kind) (machine : Option Code) (T : Nat) : Config :=
  {state := match machine with | none => 2 | some C => if C.rows.isEmpty then C.q+1 else 0,
   inputHead := 0, workHeads := List.replicate (tapes k) 0,
   workCells := List.replicate (tapes k) (List.replicate (T+1) 0),
   output := []}

def inputSymbol (F : Bits) (head : Nat) : Nat :=
  if head=0 then 0 else if head≤F.length then bitNat (F.getD (head-1) false)+1 else 3

def moveHead (h a : Nat) : Nat := h+a-1
def moveInput (n h a : Nat) : Nat := min (n+1) (moveHead h a)

def scannedWork (k : Kind) (c : Config) : List Nat :=
  (List.range (tapes k)).map fun j => (c.workCells.getD j []).getD (c.workHeads.getD j 0) 0

def defaultRow (q : Nat) : Row := ⟨q+1,[]⟩

def actualRule (k : Kind) (C : Code) (F : Bits) (c : Config) : Row :=
  C.rows.getD (rowIndex k c.state (inputSymbol F c.inputHead) (scannedWork k c))
    (defaultRow C.q)

def appendAction (k : Kind) (code : Nat) : Bits :=
  if k = .search then
    if code = 0 then [] else [decide (code=2)]
  else []

def applyRow (k : Kind) (F : Bits) (c : Config) (r : Row) : Config :=
  let K := tapes k
  {state := r.dest,
   inputHead := moveInput F.length c.inputHead (r.actions.getD K 1),
   workHeads := (List.range K).map fun j =>
     moveHead (c.workHeads.getD j 0) (r.actions.getD (K+1+j) 1),
   workCells := (List.range K).map fun j =>
     (c.workCells.getD j []).set (c.workHeads.getD j 0) (r.actions.getD j 0),
   output := c.output ++ appendAction k (r.actions.getD (2*K+1) 0)}

def step (k : Kind) (machine : Option Code) (F : Bits) (c : Config) : Config :=
  match machine with
  | none => c
  | some C =>
    if c.state<C.q then applyRow k F c (actualRule k C F c) else c

theorem invalid_frozen (k : Kind) (F : Bits) (c : Config) :
    step k none F c = c := rfl

theorem terminal_frozen {k : Kind} {C : Code} {F : Bits} {c : Config}
    (h : C.q≤c.state) : step k (some C) F c = c := by
  simp [step,show ¬ c.state<C.q by omega]

theorem origin_initial (k : Kind) (M : Option Code) (T : Nat) :
    (initial k M T).inputHead = 0 ∧
    (initial k M T).workHeads = List.replicate (tapes k) 0 ∧
    (initial k M T).workCells = List.replicate (tapes k) (List.replicate (T+1) 0) ∧
    (initial k M T).output = [] := ⟨rfl,rfl,rfl,rfl⟩

theorem inputSymbol_bound (F : Bits) (h : Nat) : inputSymbol F h < 4 := by
  unfold inputSymbol
  split
  · decide
  · split
    · cases F.getD (h-1) false <;> decide
    · decide

theorem moveHead_unit {h a : Nat} (ha : a<3) :
    moveHead h a ≤ h+1 ∧ h ≤ moveHead h a+1 := by
  unfold moveHead
  omega

theorem moveHead_left_boundary : moveHead 0 0 = 0 := rfl
theorem moveInput_right_boundary (n : Nat) : moveInput n (n+1) 2 = n+1 := by
  simp [moveInput,moveHead]

theorem moveInput_bound (n h a : Nat) : moveInput n h a ≤ n+1 := Nat.min_le_left _ _

theorem appendAction_length (k : Kind) (a : Nat) : (appendAction k a).length ≤ 1 := by
  cases k <;> simp [appendAction]
  split <;> simp

theorem step_append_only (k : Kind) (M : Option Code) (F : Bits) (c : Config) :
    ∃ suffix : Bits, suffix.length≤1 ∧ (step k M F c).output = c.output ++ suffix := by
  cases M with
  | none => exact ⟨[],by decide,by simp [step]⟩
  | some C =>
    by_cases h : c.state<C.q
    · exact ⟨appendAction k ((actualRule k C F c).actions.getD (2*tapes k+1) 0),
        appendAction_length _ _, by simp [step,h,applyRow]⟩
    · exact ⟨[],by decide,by simp [step,h]⟩

theorem decision_no_output (M : Option Code) (F : Bits) (c : Config) :
    (step .decision M F c).output = c.output := by
  cases M with
  | none => rfl
  | some C => by_cases h : c.state<C.q <;> simp [step,h,applyRow,appendAction]

theorem terminal_append_is_actual {C : Code} {F : Bits} {c : Config}
    (h : c.state<C.q) :
    (step .search (some C) F c).state = (actualRule .search C F c).dest ∧
    (step .search (some C) F c).output =
      c.output ++ appendAction .search ((actualRule .search C F c).actions.getD 5 0) := by
  simp [step,h,applyRow,tapes]

/-- A real list access occurs for every scanned legal row (no fallback). -/
theorem actualRule_member {k : Kind} {E : Bits} {C : Code} {F : Bits} {c : Config}
    (hp : parseMarked k E = some C) (hs : c.state<C.q)
    (hw : ∀ a∈scannedWork k c,a<3) :
    actualRule k C F c ∈ C.rows := by
  have hb := rowIndex_bound k C.q c.state (inputSymbol F c.inputHead) (scannedWork k c)
    hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hl := (parseMarked_rows hp).1
  have hi : rowIndex k c.state (inputSymbol F c.inputHead) (scannedWork k c) < C.rows.length := by omega
  rw [actualRule,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp

theorem actualRule_legal {k : Kind} {E : Bits} {C : Code} {F : Bits} {c : Config}
    (hp : parseMarked k E = some C) (hs : c.state<C.q)
    (hw : ∀ a∈scannedWork k c,a<3) :
    let r := actualRule k C F c
    r.dest≤C.q+1 ∧ r.actions.length=fields k ∧ ∀ a∈r.actions,a<3 :=
  (parseMarked_rows hp).2 _ (actualRule_member hp hs hw)

/-- A supplied table is a chronological list of finite configurations.
This checker only compares supplied rows. It never generates an absent row. -/
def checkChain (f : Config → Config) : List Config → Bool
  | [] => true
  | [_] => true
  | a::b::tail => decide (b=f a) && checkChain f (b::tail)

def Chain (f : Config → Config) : List Config → Prop
  | [] => True
  | [_] => True
  | a::b::tail => b=f a ∧ Chain f (b::tail)

theorem chain_check_exact (f : Config → Config) (Z : List Config) :
    checkChain f Z = true ↔ Chain f Z := by
  induction Z with
  | nil => simp [checkChain,Chain]
  | cons a as ih =>
    cases as with
    | nil => simp [checkChain,Chain]
    | cons b bs => simp [checkChain,Chain,ih]

def checkRows (k : Kind) (M : Option Code) (F : Bits) (T : Nat)
    (Z : List Config) : Bool :=
  decide (Z.length=T+1) && decide (Z.head? = some (initial k M T)) &&
    checkChain (step k M F) Z

def RowsSem (k : Kind) (M : Option Code) (F : Bits) (T : Nat)
    (Z : List Config) : Prop :=
  Z.length=T+1 ∧ Z.head? = some (initial k M T) ∧ Chain (step k M F) Z

theorem checkRows_exact (k : Kind) (M : Option Code) (F : Bits) (T : Nat)
    (Z : List Config) : checkRows k M F T Z = true ↔ RowsSem k M F T Z := by
  simp [checkRows,RowsSem,Bool.and_eq_true,chain_check_exact,and_assoc]

/-- A nonempty chain from its given first row is unique at each position. -/
theorem chain_unique (f : Config → Config) {X Y : List Config}
    (hx : Chain f X) (hy : Chain f Y) (h0 : X.head?=Y.head?) (hlen : X.length=Y.length) :
    X=Y := by
  induction X generalizing Y with
  | nil => cases Y <;> simp_all
  | cons a as ih =>
    cases Y with
    | nil => contradiction
    | cons b bs =>
      simp only [List.head?_cons,Option.some.injEq] at h0
      subst b
      cases as with
      | nil => cases bs <;> simp_all
      | cons u us =>
        cases bs with
        | nil => simp at hlen
        | cons v vs =>
          have hxu : u=f a ∧ Chain f (u::us) := hx
          have hyv : v=f a ∧ Chain f (v::vs) := hy
          have ht : u=v := hxu.1.trans hyv.1.symm
          subst v
          have htail := ih hxu.2 hyv.2 rfl (by simpa using hlen)
          simp [htail]

theorem checkRows_unique {k : Kind} {M : Option Code} {F : Bits} {T : Nat}
    {X Y : List Config} (hx : checkRows k M F T X = true)
    (hy : checkRows k M F T Y = true) : X=Y := by
  obtain ⟨lx,hx0,hxc⟩ := (checkRows_exact k M F T X).mp hx
  obtain ⟨ly,hy0,hyc⟩ := (checkRows_exact k M F T Y).mp hy
  exact chain_unique _ hxc hyc (hx0.trans hy0.symm) (lx.trans ly.symm)

/-- This is an explicit recurrence for a finite trace at a supplied
horizon. It is available in ordinary Lean and not claimed total in V⁰. -/
def makeChain (f : Config → Config) (c : Config) : Nat → List Config
  | 0 => [c]
  | t+1 => c :: makeChain f (f c) t

theorem makeChain_length (f : Config → Config) (c : Config) (t : Nat) :
    (makeChain f c t).length=t+1 := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => simp [makeChain,ih]

theorem makeChain_head (f : Config → Config) (c : Config) (t : Nat) :
    (makeChain f c t).head?=some c := by cases t <;> rfl

theorem makeChain_valid (f : Config → Config) (c : Config) (t : Nat) :
    Chain f (makeChain f c t) := by
  induction t generalizing c with
  | zero => trivial
  | succ t ih =>
    cases t with
    | zero => simp [makeChain,Chain]
    | succ t => exact ⟨rfl,ih (f c)⟩

theorem concrete_trace_exists (k : Kind) (M : Option Code) (F : Bits) (T : Nat) :
    ∃ Z, checkRows k M F T Z = true :=
  ⟨makeChain (step k M F) (initial k M T) T,
    (checkRows_exact k M F T _).mpr
      ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩⟩

/-- First terminal record: at positive time, all strict-prefix rows live,
and final row terminal. Code validity is required separately. -/
def firstTerminalRows (k : Kind) (C : Code) (F : Bits) (τ : Nat)
    (Z : List Config) : Prop :=
  RowsSem k (some C) F τ Z ∧ 0<τ ∧
  (∀ i, i<τ → (Z.getD i (initial k (some C) τ)).state<C.q) ∧
  ((Z.getD τ (initial k (some C) τ)).state=C.q ∨
   (Z.getD τ (initial k (some C) τ)).state=C.q+1)

def Term (C : Code) (F : Bits) (d τ : Nat) (Z : List Config) (W : Nat → Nat) : Prop :=
  0<d ∧ firstTerminalRows .decision C F τ Z ∧ ClockCert (F.length+2) τ d W

theorem term_clock_exact (C : Code) (F : Bits) (d τ : Nat) (Z : List Config) :
    (∃ W, Term C F d τ Z W) ↔
    0<d ∧ firstTerminalRows .decision C F τ Z ∧ τ≤(F.length+2)^d := by
  constructor
  · rintro ⟨W,hd,htr,hc⟩
    exact ⟨hd,htr,(clock_cert_iff _ _ _ (by omega) (by have := htr.2.1; omega)).mp ⟨W,hc⟩⟩
  · rintro ⟨hd,htr,hc⟩
    obtain ⟨W,hw⟩ := (clock_cert_iff _ _ _ (by omega) (by have := htr.2.1; omega)).mpr hc
    exact ⟨W,hd,htr,hw⟩

end Native


namespace Native

theorem getD_mem {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i<xs.length) :
    xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp

theorem valid_getD {xs : List Nat} (h : ∀ a∈xs,a<3) (i d : Nat) (hd : d<3) :
    xs.getD i d < 3 := by
  by_cases hi : i<xs.length
  · exact h _ (getD_mem hi)
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : xs.length≤i)] using hd

theorem valid_set {xs : List Nat} (h : ∀ a∈xs,a<3) (i a : Nat) (ha : a<3) :
    ∀ x∈xs.set i a,x<3 := by
  intro x hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  rw [List.getElem?_set] at hj
  split at hj
  · split at hj
    · simpa [Option.some.inj hj] using ha
    · contradiction
  · exact h x (List.mem_iff_getElem?.mpr ⟨j,hj⟩)

def Inv (k : Kind) (M : Option Code) (F : Bits) (T i : Nat) (c : Config) : Prop :=
  c.state≤codeQ M+1 ∧ c.inputHead≤F.length+1 ∧
  c.workHeads.length=tapes k ∧ (∀ h∈c.workHeads,h≤i) ∧
  c.workCells.length=tapes k ∧
  (∀ xs∈c.workCells,xs.length=T+1 ∧ ∀ a∈xs,a<3) ∧
  c.output.length≤i

theorem initial_inv (k : Kind) (M : Option Code) (F : Bits) (T : Nat) :
    Inv k M F T 0 (initial k M T) := by
  cases M <;> simp [Inv,initial,codeQ,List.mem_replicate]
  split <;> omega

theorem inv_mono {k : Kind} {M : Option Code} {F : Bits} {T i j : Nat} {c : Config}
    (h : Inv k M F T i c) (hi : i≤j) : Inv k M F T j c := by
  obtain ⟨hs,hin,hh,hb,hc,hval,ho⟩ := h
  exact ⟨hs,hin,hh,fun x hx => Nat.le_trans (hb x hx) hi,
    hc,hval,Nat.le_trans ho hi⟩

theorem inv_scanned {k : Kind} {M : Option Code} {F : Bits} {T i : Nat} {c : Config}
    (h : Inv k M F T i c) : ∀ a∈scannedWork k c,a<3 := by
  intro a ha
  obtain ⟨j,hj,ha'⟩ := List.mem_map.mp ha
  have hj' := List.mem_range.mp hj
  rw [← ha']
  obtain ⟨_,_,_,_,hc,hval,_⟩ := h
  have hcell := hval (c.workCells.getD j []) (getD_mem (show j<c.workCells.length by omega))
  exact valid_getD hcell.2 _ _ (by decide)

theorem inv_applyRow {k : Kind} {C : Code} {F : Bits} {T i : Nat} {c : Config} {r : Row}
    (h : Inv k (some C) F T i c)
    (hr : r.dest≤C.q+1 ∧ r.actions.length=fields k ∧ ∀ a∈r.actions,a<3) :
    Inv k (some C) F T (i+1) (applyRow k F c r) := by
  obtain ⟨hs,hin,hh,hb,hc,hval,ho⟩ := h
  refine ⟨hr.1,moveInput_bound _ _ _,by simp [applyRow],?_,by simp [applyRow],?_,?_⟩
  · intro x hx
    change x ∈ (List.range (tapes k)).map _ at hx
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    have hhead := hb (c.workHeads.getD j 0) (getD_mem (show j<c.workHeads.length by omega))
    have hmove := (moveHead_unit (h:=c.workHeads.getD j 0)
      (valid_getD hr.2.2 (tapes k+1+j) 1 (by decide))).1
    rw [← he]
    omega
  · intro xs hx
    change xs ∈ (List.range (tapes k)).map _ at hx
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    have hcval := hval (c.workCells.getD j []) (getD_mem (show j<c.workCells.length by omega))
    rw [← he]
    exact ⟨by rw [List.length_set,hcval.1],
      valid_set hcval.2 _ _ (valid_getD hr.2.2 j 0 (by decide))⟩
  · simp only [applyRow,List.length_append]
    have hh := appendAction_length k (r.actions.getD (2*tapes k+1) 0)
    omega

theorem inv_step {k : Kind} {E : Bits} {M : Option Code} {F : Bits} {T i : Nat} {c : Config}
    (hp : parseMarked k E = M) (h : Inv k M F T i c) :
    Inv k M F T (i+1) (step k M F c) := by
  cases M with
  | none => exact inv_mono h (by omega)
  | some C =>
    by_cases hs : c.state<C.q
    · have hr := actualRule_legal (F:=F) hp hs (inv_scanned h)
      simpa [step,hs] using inv_applyRow h hr
    · simpa [step,hs] using inv_mono h (j:=i+1) (by omega)

/-- Real supplied configurations satisfy time/space bounds from true
origins, and all work cells remain ternary. No head coordinates are advice. -/
theorem chain_inv {k : Kind} {E : Bits} {M : Option Code} {F : Bits} {T i : Nat}
    {c : Config} {tail : List Config}
    (hp : parseMarked k E = M) (h : Inv k M F T i c)
    (hc : Chain (step k M F) (c::tail)) :
    ∀ j, j < (c::tail).length →
      Inv k M F T (i+j) ((c::tail).getD j c) := by
  induction tail generalizing c i with
  | nil =>
    intro j hj
    have he : j=0 := by simpa using hj
    subst j
    simpa using h
  | cons a as ih =>
    intro j hj
    cases j with
    | zero => simpa using h
    | succ j =>
      have hc' : a=step k M F c ∧ Chain (step k M F) (a::as) := hc
      have ha : Inv k M F T (i+1) a := hc'.1.symm ▸ inv_step hp h
      have hj' : j<(a::as).length := by simpa using hj
      have hv := ih ha hc'.2 j hj'
      have he : (c::a::as).getD (j+1) c = (a::as).getD j a := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj']
      rw [he]
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using hv

theorem checked_trace_inv {k : Kind} {E : Bits} {M : Option Code} {F : Bits} {T : Nat}
    {Z : List Config} (hp : parseMarked k E = M)
    (hz : checkRows k M F T Z=true) :
    ∀ j, j≤T → Inv k M F T j (Z.getD j (initial k M T)) := by
  obtain ⟨hl,h0,hc⟩ := (checkRows_exact k M F T Z).mp hz
  obtain ⟨tail,he⟩ := List.head?_eq_some_iff.mp h0
  subst Z
  intro j hj
  have hb : j<(initial k M T::tail).length := by omega
  simpa using chain_inv hp (initial_inv k M F T) hc j hb

/-- Reading a work cell after a write: exactly the scanned cell is
overwritten, not hidden addresses elsewhere. -/
theorem one_cell_write {xs : List Nat} {i j a : Nat} (_hi : i<xs.length) (hj : j<xs.length) :
    (xs.set i a).getD j 0 = if i=j then a else xs.getD j 0 := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_set]
  by_cases he : i=j
  · simp [he, hj]
  · simp [he,List.getD_eq_getElem?_getD]
end Native


namespace Native

def oneHot (n i : Nat) : Bits := (List.range n).map fun j => decide (j=i)

theorem oneHot_length (n i : Nat) : (oneHot n i).length=n := by simp [oneHot]

theorem oneHot_get {n i j : Nat} (hj : j<n) :
    (oneHot n i).getD j false = decide (j=i) := by
  simp [oneHot,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj]

def decodeHot (n : Nat) (w : Bits) : Option Nat :=
  let i := w.findIdx id
  if i<n && w==oneHot n i then some i else none

theorem oneHot_findIdx {n i : Nat} (hi : i<n) : (oneHot n i).findIdx id=i := by
  have hm : true ∈ oneHot n i := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i,by simp [oneHot,List.getElem?_map,List.getElem?_range hi]⟩
  have hlt : (oneHot n i).findIdx id < (oneHot n i).length :=
    List.findIdx_lt_length.mpr ⟨true,hm,rfl⟩
  have hv := List.findIdx_getElem (w:=hlt)
  have he : (oneHot n i).getD ((oneHot n i).findIdx id) false = true := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]
    exact hv
  rw [oneHot_get (by simpa [oneHot_length] using hlt)] at he
  simpa using he

theorem decodeHot_exact {n i : Nat} {w : Bits} :
    decodeHot n w = some i ↔ i<n ∧ w=oneHot n i := by
  constructor
  · intro h
    unfold decodeHot at h
    dsimp only at h
    split at h
    · rename_i hgood
      have he := Option.some.inj h
      subst i
      simpa [Bool.and_eq_true] using hgood
    · contradiction
  · rintro ⟨hi,rfl⟩
    simp [decodeHot,oneHot_findIdx hi,hi]

def decodeTrit (w : Bits) : Option Nat :=
  if w.length=2 && beValue w<3 then some (beValue w) else none

theorem decodeTrit_encode (a : Nat) (ha : a<3) :
    decodeTrit (beBits 2 a) = some a := by
  simp [decodeTrit,beBits_length,beBits_value 2 a (by omega),ha]

def decodeList {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x::xs => do
      let y ← f x
      let ys ← decodeList f xs
      pure (y::ys)

theorem decodeList_map {α β : Type} (enc : α→β) (dec : β→Option α) (xs : List α)
    (h : ∀ x∈xs, dec (enc x)=some x) :
    decodeList dec (xs.map enc)=some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hd := h x (by simp)
    have hr := ih (fun a ha => h a (by simp [ha]))
    simp [decodeList,hd,hr]

/-- Literal fields of one chronological row. Each position/state is one-hot;
work trits are literal two-bit fields. Search outputs are padded with zero
bits through T, decision rows have no output fields. Global polynomial pairing
is not encoded here; this is a finite nested-array representation. -/
structure WireRow where
  state : Bits
  inputHead : Bits
  workHeads : List Bits
  workCells : List (List Bits)
  outLength : Bits
  outBits : Bits
  deriving DecidableEq, Repr

def encodeWire (k : Kind) (q n T : Nat) (c : Config) : WireRow :=
  {state := oneHot (q+2) c.state,
   inputHead := oneHot (n+2) c.inputHead,
   workHeads := c.workHeads.map (oneHot (T+1)),
   workCells := c.workCells.map (fun xs => xs.map (beBits 2)),
   outLength := if k=.search then oneHot (T+1) c.output.length else [],
   outBits := if k=.search then c.output ++ List.replicate (T+1-c.output.length) false else []}

def decodeWire (k : Kind) (q n T : Nat) (w : WireRow) : Option Config := do
  let s ← decodeHot (q+2) w.state
  let ih ← decodeHot (n+2) w.inputHead
  let wh ← decodeList (decodeHot (T+1)) w.workHeads
  let wc ← decodeList (decodeList decodeTrit) w.workCells
  if !(wh.length == tapes k && wc.length == tapes k &&
    wc.all (fun xs=>xs.length==T+1)) then none else
  if k=.search then
    let l ← decodeHot (T+1) w.outLength
    if w.outBits.length==T+1 && w.outBits == (w.outBits.take l ++ List.replicate (T+1-l) false)
    then some ⟨s,ih,wh,wc,w.outBits.take l⟩ else none
  else
    if w.outLength.isEmpty && w.outBits.isEmpty
    then some ⟨s,ih,wh,wc,[]⟩ else none

theorem decodeWire_encode {k : Kind} {M : Option Code} {F : Bits} {T i : Nat} {c : Config}
    (h : Inv k M F T i c) (hi : i≤T)
    (hout : k=.decision → c.output=[]) :
    decodeWire k (codeQ M) F.length T (encodeWire k (codeQ M) F.length T c) = some c := by
  obtain ⟨hs,hinput,hhl,hh,hcl,hc,houtb⟩ := h
  have hs' : decodeHot (codeQ M+2) (oneHot (codeQ M+2) c.state)=some c.state :=
    decodeHot_exact.mpr ⟨by omega,rfl⟩
  have hin' : decodeHot (F.length+2) (oneHot (F.length+2) c.inputHead)=some c.inputHead :=
    decodeHot_exact.mpr ⟨by omega,rfl⟩
  have hheads : decodeList (decodeHot (T+1)) (c.workHeads.map (oneHot (T+1)))=some c.workHeads :=
    decodeList_map _ _ _ (fun a ha => decodeHot_exact.mpr ⟨by have := hh a ha; omega,rfl⟩)
  have hcells : decodeList (decodeList decodeTrit)
      (c.workCells.map (fun xs=>xs.map (beBits 2)))=some c.workCells :=
    decodeList_map _ _ _ (fun xs hx => decodeList_map _ _ _ (fun a ha => decodeTrit_encode a ((hc xs hx).2 a ha)))
  have hlen : (c.output ++ List.replicate (T+1-c.output.length) false).length=T+1 := by simp; omega
  have htake : (c.output ++ List.replicate (T+1-c.output.length) false).take c.output.length=c.output := by simp
  have houtHot : decodeHot (T+1) (oneHot (T+1) c.output.length)=some c.output.length :=
    decodeHot_exact.mpr ⟨by omega,rfl⟩
  cases k
  · simp [decodeWire,encodeWire,hs',hin',hheads,hcells,hhl,hcl,houtHot,hlen,htake]
    exact fun x hx => (hc x hx).1
  · have ho := hout rfl
    cases c
    simp_all [decodeWire,encodeWire]

def checkRank (q : Nat) (R : List Bits) : Bool :=
  decide (R.length=q+2) &&
    (List.range (q+2)).all (fun i =>
      decide ((R.getD i []).length=width q ∧ beValue (R.getD i [])=i)) &&
      decide ((R.getD (q+1) []).head?=some true)

theorem checkRank_exact (q : Nat) (R : List Bits) :
    checkRank q R=true ↔ RankOK q (width q) R := by
  simp [checkRank,RankOK,List.all_eq_true,Bool.and_eq_true,List.mem_range,and_assoc]

/-- Static header for an invalid table: use the original positive q if
the raw marked header parses; otherwise use the paper's dummy q=1. -/
def traceQ (E : Bits) : Nat :=
  match (unmark E).bind header with
  | some (q,_) => if q>0 then q else 1
  | none => 1

/-- Empty rows mark an invalid frozen table, retaining its usable header.
A successfully parsed table has q>0 and nonempty literal rows. -/
def traceMachine (k : Kind) (E : Bits) : Option Code :=
  match parseMarked k E with
  | some C => some C
  | none => some ⟨traceQ E,[]⟩

theorem traceMachine_valid {k : Kind} {E : Bits} {C : Code}
    (h : parseMarked k E=some C) : traceMachine k E=some C := by
  simp [traceMachine,h]

theorem traceMachine_invalid {k : Kind} {E : Bits}
    (h : parseMarked k E=none) : codeQ (traceMachine k E)=traceQ E ∧
      (initial k (traceMachine k E) 0).state=traceQ E+1 := by
  simp [traceMachine,h,codeQ,initial]

theorem invalid_machine_initial_freeze {k : Kind} {E F : Bits} {T : Nat}
    (h : parseMarked k E=none) :
    step k (traceMachine k E) F (initial k (traceMachine k E) T) =
      initial k (traceMachine k E) T := by
  simp [traceMachine,h,initial,step,show ¬traceQ E+1<traceQ E by omega]

theorem traceQ_usable {E raw body : Bits} {q : Nat} (hm : unmark E=some raw)
    (hh : header raw=some (q,body)) (hq : q>0) : traceQ E=q := by
  simp [traceQ,hm,hh,hq]

theorem legal_initial_live {k : Kind} {E : Bits} {C : Code} {T : Nat}
    (h : parseMarked k E=some C) : (initial k (some C) T).state=0 := by
  have hq := (parseMarked_exact h).choose_spec.2.1
  have hlen := (parseMarked_rows h).1
  have hne : ¬ C.rows=[] := by
    intro he
    rw [he] at hlen
    have hscan : 0<scans k := by cases k <;> decide
    have hprod := Nat.mul_pos hq hscan
    simp only [List.length_nil] at hlen
    omega
  simp [initial,hne]

/-- Full supplied trace check at fixed horizon: marker, actual static rank
and literal bit-vector rows. Invalid tables freeze rejecting and retain
a usable positive header or dummy q=1. Input marker must be valid. -/
def checkWireTrace (k : Kind) (E F : Bits) (T : Nat)
    (R : List Bits) (Z : List WireRow) : Bool :=
  let M := traceMachine k E
  match unmark F with
  | none => false
  | some raw =>
    if checkRank (codeQ M) R then
      match decodeList (decodeWire k (codeQ M) raw.length T) Z with
      | none => false
      | some cs => checkRows k M raw T cs
    else false

theorem wireTrace_exact {k : Kind} {E F : Bits} {T : Nat} {R : List Bits}
    {Z : List WireRow} {raw : Bits} (hf : unmark F=some raw) :
    checkWireTrace k E F T R Z=true ↔
    RankOK (codeQ (traceMachine k E)) (width (codeQ (traceMachine k E))) R ∧
    ∃ cs, decodeList (decodeWire k (codeQ (traceMachine k E)) raw.length T) Z=some cs ∧
      RowsSem k (traceMachine k E) raw T cs := by
  unfold checkWireTrace
  dsimp only
  rw [hf]
  cases hr : checkRank (codeQ (traceMachine k E)) R
  · have hn : ¬RankOK (codeQ (traceMachine k E)) (width (codeQ (traceMachine k E))) R :=
      fun h => by rw [(checkRank_exact _ _).mpr h] at hr; contradiction
    simp [hn]
  · have h := (checkRank_exact _ _).mp hr
    cases hd : decodeList (decodeWire k (codeQ (traceMachine k E)) raw.length T) Z
    · simp [h,hd]
    · simp [h,hd,checkRows_exact]
end Native


namespace Native

theorem decision_chain_empty {M : Option Code} {F : Bits} {c : Config} {tail : List Config}
    (hc : Chain (step .decision M F) (c::tail)) (he : c.output=[]) :
    ∀ x∈c::tail,x.output=[] := by
  induction tail generalizing c with
  | nil => simp [he]
  | cons a as ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with h | h | h
    · simpa [h] using he
    · have ha : a=step .decision M F c ∧ Chain (step .decision M F) (a::as) := hc
      rw [h,ha.1,decision_no_output,he]
    · have ha : a=step .decision M F c ∧ Chain (step .decision M F) (a::as) := hc
      have h' : a.output=[] := by rw [ha.1,decision_no_output,he]
      exact ih ha.2 h' x (by simp [h])

theorem checked_wire_roundtrip_valid {k : Kind} {E F : Bits} {C : Code}
    {T : Nat} {Z : List Config}
    (hp : parseMarked k E=some C) (hz : checkRows k (some C) F T Z=true) :
    checkWireTrace k E (mark F) T (rankRows C.q)
      (Z.map (encodeWire k C.q F.length T))=true := by
  have htm := traceMachine_valid hp
  obtain ⟨hl,h0,hc⟩ := (checkRows_exact k (some C) F T Z).mp hz
  have hround : decodeList (decodeWire k C.q F.length T)
      (Z.map (encodeWire k C.q F.length T))=some Z := by
    apply decodeList_map
    intro x hx
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
    have hlt : j<Z.length := by obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.mp hj; exact hh
    have he : Z.getD j (initial k (some C) T)=x := by
      simp [List.getD_eq_getElem?_getD,hj]
    have hjT : j≤T := by omega
    have hinv := checked_trace_inv hp hz j hjT
    rw [he] at hinv
    apply decodeWire_encode hinv hjT
    intro hkind
    subst k
    obtain ⟨tail,ht⟩ := List.head?_eq_some_iff.mp h0
    rw [ht] at hc hx
    exact decision_chain_empty hc rfl x hx
  apply (wireTrace_exact (unmark_mark F)).mpr
  rw [htm]
  exact ⟨rankRows_ok C.q,Z,hround,hl,h0,hc⟩

theorem actual_wire_trace_exists {k : Kind} {E F : Bits} {C : Code} {T : Nat}
    (hp : parseMarked k E=some C) :
    ∃ Z : List WireRow, checkWireTrace k E (mark F) T (rankRows C.q) Z=true := by
  obtain ⟨cs,hcs⟩ := concrete_trace_exists k (some C) F T
  exact ⟨cs.map (encodeWire k C.q F.length T),checked_wire_roundtrip_valid hp hcs⟩

/-- Genuine literal one-hot clock rectangle, not a dynamically huge value. -/
def WireClock (b τ d : Nat) (W : List Bits) : Prop :=
  ∃ vals : List Nat, decodeList (decodeHot (τ+1)) W=some vals ∧
    vals.length=d+1 ∧ ClockCert b τ d (fun i=>vals.getD i 0)

theorem wireClock_exact (b τ d : Nat) (hb : 1≤b) (ht : 1≤τ) :
    (∃ W, WireClock b τ d W) ↔ τ≤b^d := by
  constructor
  · rintro ⟨W,vals,_,_,hv⟩
    exact (clock_cert_iff b τ d hb ht).mp ⟨_,hv⟩
  · intro hpow
    let vals := (List.range (d+1)).map (capped b τ)
    have hvals : ∀ i, i≤d → vals.getD i 0=capped b τ i := by
      intro i hi
      simp [vals,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega : i<d+1)]
    have henc : decodeList (decodeHot (τ+1)) (vals.map (oneHot (τ+1)))=some vals := by
      apply decodeList_map
      intro a ha
      obtain ⟨i,hi,he⟩ := List.mem_map.mp ha
      have hcap := capped_eq b τ i hb ht
      have hm := Nat.min_le_left τ (b^i)
      exact decodeHot_exact.mpr ⟨by omega,rfl⟩
    refine ⟨vals.map (oneHot (τ+1)),vals,henc,by simp [vals],?_⟩
    constructor
    · change vals.getD 0 0 = 1
      rw [hvals 0 (by omega)]; rfl
    constructor
    · intro i hi
      change vals.getD (i+1) 0 = min τ (b * vals.getD i 0)
      rw [hvals (i+1) (by omega),hvals i (by omega)]
      rfl
    · change vals.getD d 0 = τ
      rw [hvals d (by omega)]
      exact (capped_clock_iff b τ d hb ht).mpr hpow

/-- Concrete regression inputs, exact Track-A numeric action mapping:
writes 0/1/2; moves left/still/right; output 0/1/2 = none/0/1. -/
def testCode (k : Kind) (q : Nat) (act : Nat) : Bits :=
  mark (List.replicate q true ++ [false] ++
    (List.range (q*scans k)).flatMap fun i =>
      beBits (width q) (i/(scans k)+1) ++
      ((List.replicate (tapes k) 0 ++ List.replicate (tapes k+1) 1 ++
       (if k=Kind.search then [act] else [])).flatMap (beBits 2)))

#eval (testCode .search 1 2).length
#eval (testCode .decision 1 0).length
#eval (parseMarked .search (testCode .search 1 2)).isSome
#eval (parseMarked .decision (testCode .decision 1 0)).isSome
#eval let M := parseMarked .search (testCode .search 1 2)
      let c := step .search M [] (initial .search M 1)
      (c.state,c.output,decide (step .search M [] c=c))

end Native


namespace Native

/-- Fixed-width lossless bit codec. Goodness describes actual field sizes,
not any semantic correctness of the witness. The exact decoder theorem
makes trailing/missing bits impossible. -/
structure Codec (α : Type) where
  size : Nat
  good : α → Prop
  encode : α → Bits
  decode : Bits → Option α
  encode_size : ∀ x, good x → (encode x).length=size
  exact_decode : ∀ w x, decode w=some x ↔ good x ∧ encode x=w

def bitsCodec (n : Nat) : Codec Bits where
  size := n
  good w := w.length=n
  encode := id
  decode w := if w.length=n then some w else none
  encode_size _ h := h
  exact_decode := by
    intro w x
    by_cases h : w.length=n
    · simp [h]; constructor
      · intro he; subst x; exact ⟨h,rfl⟩
      · exact fun hx => hx.2.symm
    · simp [h]; intro hx he; exact h (he ▸ hx)

theorem codec_take_append {α β : Type} (A : Codec α) (B : Codec β)
    {a : α} {b : β} (ha : A.good a) :
    (A.encode a ++ B.encode b).take A.size = A.encode a := by
  rw [← A.encode_size a ha]
  simp

theorem codec_drop_append {α β : Type} (A : Codec α) (B : Codec β)
    {a : α} {b : β} (ha : A.good a) :
    (A.encode a ++ B.encode b).drop A.size = B.encode b := by
  rw [← A.encode_size a ha]
  simp

def pairCodec {α β : Type} (A : Codec α) (B : Codec β) : Codec (α×β) where
  size := A.size+B.size
  good x := A.good x.1 ∧ B.good x.2
  encode x := A.encode x.1 ++ B.encode x.2
  decode w := do
    let a ← A.decode (w.take A.size)
    let b ← B.decode (w.drop A.size)
    pure (a,b)
  encode_size := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    simp [A.encode_size a ha,B.encode_size b hb]
  exact_decode := by
    rintro w ⟨a,b⟩
    constructor
    · intro h
      cases ha : A.decode (w.take A.size) with
      | none => simp [ha] at h
      | some x =>
        cases hb : B.decode (w.drop A.size) with
        | none => simp [ha,hb] at h
        | some y =>
          simp [ha,hb] at h
          obtain ⟨hx,hy⟩ := h
          subst x
          subst y
          obtain ⟨hga,hea⟩ := (A.exact_decode _ _).mp ha
          obtain ⟨hgb,heb⟩ := (B.exact_decode _ _).mp hb
          exact ⟨⟨hga,hgb⟩,by change A.encode a ++ B.encode b = w; rw [hea,heb,List.take_append_drop]⟩
    · rintro ⟨⟨ha,hb⟩,rfl⟩
      simp [codec_take_append A B ha,codec_drop_append A B ha,
        (A.exact_decode _ _).mpr ⟨ha,rfl⟩,(B.exact_decode _ _).mpr ⟨hb,rfl⟩]

def nilCodec (α : Type) : Codec (List α) where
  size := 0
  good xs := xs=[]
  encode _ := []
  decode w := if w.isEmpty then some [] else none
  encode_size _ _ := rfl
  exact_decode := by intro w xs; cases w <;> cases xs <;> simp

def consCodec {α : Type} (A : Codec α) (B : Codec (List α)) : Codec (List α) where
  size := A.size+B.size
  good xs := match xs with | [] => False | x::rest => A.good x ∧ B.good rest
  encode xs := match xs with | [] => [] | x::rest => A.encode x ++ B.encode rest
  decode w := do
    let x ← A.decode (w.take A.size)
    let xs ← B.decode (w.drop A.size)
    pure (x::xs)
  encode_size := by
    intro xs hx
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨ha,hb⟩ := hx
      simp [A.encode_size x ha,B.encode_size xs hb]
  exact_decode := by
    intro w xs
    cases xs with
    | nil =>
      constructor
      · intro h
        cases ha : A.decode (w.take A.size) <;> cases hb : B.decode (w.drop A.size) <;> simp [ha,hb] at h
      · intro h; exact False.elim h.1
    | cons a b =>
      constructor
      · intro h
        cases ha : A.decode (w.take A.size) with
        | none => simp [ha] at h
        | some x =>
          cases hb : B.decode (w.drop A.size) with
          | none => simp [ha,hb] at h
          | some y =>
            simp [ha,hb] at h
            obtain ⟨hx,hy⟩ := h
            subst x
            subst y
            obtain ⟨hga,hea⟩ := (A.exact_decode _ _).mp ha
            obtain ⟨hgb,heb⟩ := (B.exact_decode _ _).mp hb
            exact ⟨⟨hga,hgb⟩,by change A.encode a ++ B.encode b = w; rw [hea,heb,List.take_append_drop]⟩
      · rintro ⟨⟨ha,hb⟩,rfl⟩
        simp [codec_take_append A B ha,codec_drop_append A B ha,
          (A.exact_decode _ _).mpr ⟨ha,rfl⟩,(B.exact_decode _ _).mpr ⟨hb,rfl⟩]

def listCodec {α : Type} (A : Codec α) : Nat → Codec (List α)
  | 0 => nilCodec α
  | n+1 => consCodec A (listCodec A n)

theorem listCodec_size {α : Type} (A : Codec α) (n : Nat) :
    (listCodec A n).size=n*A.size := by
  induction n with
  | zero => simp [listCodec,nilCodec]
  | succ n ih => simp [listCodec,consCodec,ih,Nat.succ_mul,Nat.add_comm]

theorem listCodec_good {α : Type} (A : Codec α) (n : Nat) (xs : List α) :
    (listCodec A n).good xs ↔ xs.length=n ∧ ∀ x∈xs,A.good x := by
  induction n generalizing xs with
  | zero =>
    cases xs <;> simp [listCodec,nilCodec]
  | succ n ih =>
    cases xs with
    | nil => simp [listCodec,consCodec]
    | cons x xs =>
      simp [listCodec,consCodec,ih]
      constructor
      · rintro ⟨ha,hl,hxs⟩
        exact ⟨hl,ha,hxs⟩
      · rintro ⟨hl,ha,hxs⟩
        exact ⟨ha,hl,hxs⟩

/-- Reusable codec transport for an exactly invertible structured row. -/
def isoCodec {α β : Type} (A : Codec α) (to : β→α) (back : α→β)
    (hleft : ∀ a,to (back a)=a) (hright : ∀ b,back (to b)=b) : Codec β where
  size := A.size
  good b := A.good (to b)
  encode b := A.encode (to b)
  decode w := (A.decode w).map back
  encode_size b h := A.encode_size (to b) h
  exact_decode := by
    intro w b
    constructor
    · intro h
      cases hd : A.decode w with
      | none => simp [hd] at h
      | some a =>
        have he : back a=b := by simpa [hd] using h
        have ha : to b=a := by rw [← he,hleft]
        rw [ha]
        exact (A.exact_decode _ _).mp hd
    · intro h
      have hd := (A.exact_decode w (to b)).mpr h
      simp [hd,hright]

abbrev WireTuple := Bits × Bits × List Bits × List (List Bits) × Bits × Bits

def wireTuple (w : WireRow) : WireTuple :=
  (w.state,w.inputHead,w.workHeads,w.workCells,w.outLength,w.outBits)

def wireStruct (x : WireTuple) : WireRow :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩

def outWidth (k : Kind) (T : Nat) : Nat := if k=.search then T+1 else 0

def tupleCodec (k : Kind) (q n T : Nat) : Codec WireTuple :=
  pairCodec (bitsCodec (q+2)) (pairCodec (bitsCodec (n+2))
    (pairCodec (listCodec (bitsCodec (T+1)) (tapes k))
      (pairCodec (listCodec (listCodec (bitsCodec 2) (T+1)) (tapes k))
        (pairCodec (bitsCodec (outWidth k T)) (bitsCodec (outWidth k T))))))

def wireCodec (k : Kind) (q n T : Nat) : Codec WireRow :=
  isoCodec (tupleCodec k q n T) wireTuple wireStruct
    (by rintro ⟨a,b,c,d,e,f⟩;rfl) (by intro w; cases w;rfl)

theorem wireCodec_size (k : Kind) (q n T : Nat) :
    (wireCodec k q n T).size =
      q+2+(n+2)+(3*tapes k)*(T+1)+2*outWidth k T := by
  cases k <;> simp [wireCodec,isoCodec,tupleCodec,pairCodec,bitsCodec,listCodec_size,tapes,outWidth] <;> omega

theorem wireCodec_good (k : Kind) (q n T : Nat) (w : WireRow) :
    (wireCodec k q n T).good w ↔
    w.state.length=q+2 ∧ w.inputHead.length=n+2 ∧
    w.workHeads.length=tapes k ∧ (∀ h∈w.workHeads,h.length=T+1) ∧
    w.workCells.length=tapes k ∧
    (∀ xs∈w.workCells,xs.length=T+1 ∧ ∀ a∈xs,a.length=2) ∧
    w.outLength.length=outWidth k T ∧ w.outBits.length=outWidth k T := by
  simp [wireCodec,isoCodec,tupleCodec,wireTuple,pairCodec,bitsCodec,listCodec_good,and_assoc]

theorem encodeWire_packable {k : Kind} {M : Option Code} {F : Bits} {T i : Nat} {c : Config}
    (h : Inv k M F T i c) (hi : i≤T) :
    (wireCodec k (codeQ M) F.length T).good (encodeWire k (codeQ M) F.length T c) := by
  obtain ⟨_,_,hheads,_,hcells,hval,hout⟩ := h
  rw [wireCodec_good]
  simp only [encodeWire,oneHot_length,List.length_map,hheads,hcells,true_and]
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,_,he⟩ := List.mem_map.mp hx
    rw [← he,oneHot_length]
  · intro xs hx
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hx
    rw [← he]
    exact ⟨by simpa using (hval a ha).1, fun b hb => by
      obtain ⟨z,_,hz⟩ := List.mem_map.mp hb
      rw [← hz,beBits_length]⟩
  · cases k <;> simp [outWidth,oneHot_length]
  · cases k <;> simp [outWidth]
    omega

def packedCodec (k : Kind) (q n T : Nat) : Codec (List Bits × List WireRow) :=
  pairCodec (listCodec (bitsCodec (width q)) (q+2))
    (listCodec (wireCodec k q n T) (T+1))

def packTrace (k : Kind) (q n T : Nat) (R : List Bits) (Z : List WireRow) : Bits :=
  mark ((packedCodec k q n T).encode (R,Z))

def unpackTrace (k : Kind) (q n T : Nat) (w : Bits) :
    Option (List Bits × List WireRow) :=
  (unmark w).bind (packedCodec k q n T).decode

theorem unpackTrace_exact {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow} {w : Bits} :
    unpackTrace k q n T w=some (R,Z) ↔
      (packedCodec k q n T).good (R,Z) ∧ w=packTrace k q n T R Z := by
  constructor
  · intro h
    unfold unpackTrace at h
    cases hm : unmark w with
    | none => simp [hm] at h
    | some raw =>
      have hd : (packedCodec k q n T).decode raw=some (R,Z) := by simpa [hm] using h
      obtain ⟨hg,he⟩ := ((packedCodec k q n T).exact_decode _ _).mp hd
      exact ⟨hg, (unmark_exact hm).trans (by rw [← he];rfl)⟩
  · rintro ⟨hg,rfl⟩
    simp [unpackTrace,packTrace,unmark_mark,
      ((packedCodec k q n T).exact_decode _ _).mpr ⟨hg,rfl⟩]

theorem packedCodec_size (k : Kind) (q n T : Nat) :
    (packedCodec k q n T).size =
      (q+2)*width q+(T+1)*(q+2+(n+2)+(3*tapes k)*(T+1)+2*outWidth k T) := by
  simp [packedCodec,pairCodec,listCodec_size,bitsCodec,wireCodec_size]

theorem packTrace_length {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (h : (packedCodec k q n T).good (R,Z)) :
    (packTrace k q n T R Z).length =
      (q+2)*width q+(T+1)*(q+2+(n+2)+(3*tapes k)*(T+1)+2*outWidth k T)+1 := by
  simp [packTrace,mark,(packedCodec k q n T).encode_size _ h,packedCodec_size]

/-- Packed trace checker on one actual marked Boolean word. -/
def checkPackedTrace (k : Kind) (E F : Bits) (T : Nat) (w : Bits) : Bool :=
  match unmark F with
  | none => false
  | some raw =>
    match unpackTrace k (codeQ (traceMachine k E)) raw.length T w with
    | none => false
    | some (R,Z) => checkWireTrace k E F T R Z

theorem checkPacked_exact {k : Kind} {E F : Bits} {T : Nat} {w raw : Bits}
    (hf : unmark F=some raw) :
    checkPackedTrace k E F T w=true ↔
    ∃ R Z, (packedCodec k (codeQ (traceMachine k E)) raw.length T).good (R,Z) ∧
      w=packTrace k (codeQ (traceMachine k E)) raw.length T R Z ∧
      checkWireTrace k E F T R Z=true := by
  unfold checkPackedTrace
  rw [hf]
  dsimp only
  cases hu : unpackTrace k (codeQ (traceMachine k E)) raw.length T w with
  | none =>
    dsimp only
    constructor
    · intro h; contradiction
    · rintro ⟨R,Z,hg,he,_⟩
      have hh := unpackTrace_exact.mpr ⟨hg,he⟩
      rw [hu] at hh
      contradiction
  | some p =>
    obtain ⟨R,Z⟩ := p
    dsimp only
    have h := unpackTrace_exact.mp hu
    constructor
    · intro hh
      exact ⟨R,Z,h.1,h.2,hh⟩
    · rintro ⟨R',Z',hg,he,hh⟩
      have hv := unpackTrace_exact.mpr ⟨hg,he⟩
      rw [hu] at hv
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hv)
      exact hh

end Native


namespace Native

theorem rankRows_packable (q : Nat) :
    (listCodec (bitsCodec (width q)) (q+2)).good (rankRows q) := by
  rw [listCodec_good]
  constructor
  · simp [rankRows]
  · intro w hw
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hw
    rw [← hi]
    exact beBits_length _ _

theorem checked_packed_roundtrip_valid {k : Kind} {E F : Bits} {C : Code}
    {T : Nat} {cs : List Config}
    (hp : parseMarked k E=some C) (hz : checkRows k (some C) F T cs=true) :
    checkPackedTrace k E (mark F) T
      (packTrace k C.q F.length T (rankRows C.q)
        (cs.map (encodeWire k C.q F.length T))) = true := by
  have hm := traceMachine_valid hp
  obtain ⟨hl,_,_⟩ := (checkRows_exact k (some C) F T cs).mp hz
  have hgood : (listCodec (wireCodec k C.q F.length T) (T+1)).good
      (cs.map (encodeWire k C.q F.length T)) := by
    rw [listCodec_good]
    constructor
    · simp [hl]
    · intro w hw
      obtain ⟨c,hc,he⟩ := List.mem_map.mp hw
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
      have hi' : i<cs.length := by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hi; exact h
      have hidx : cs.getD i (initial k (some C) T)=c := by simp [List.getD_eq_getElem?_getD,hi]
      have hj : i≤T := by omega
      have hv := checked_trace_inv hp hz i hj
      rw [hidx] at hv
      rw [← he]
      exact encodeWire_packable hv hj
  apply (checkPacked_exact (unmark_mark F)).mpr
  rw [hm]
  exact ⟨rankRows C.q, cs.map (encodeWire k C.q F.length T),
    ⟨rankRows_packable C.q,hgood⟩,rfl,checked_wire_roundtrip_valid hp hz⟩

theorem actual_packed_trace_exists {k : Kind} {E F : Bits} {C : Code} {T : Nat}
    (hp : parseMarked k E=some C) :
    ∃ w, checkPackedTrace k E (mark F) T w=true := by
  obtain ⟨cs,hcs⟩ := concrete_trace_exists k (some C) F T
  exact ⟨_,checked_packed_roundtrip_valid hp hcs⟩

theorem traceQ_le (E : Bits) : traceQ E ≤ E.length+1 := by
  unfold traceQ
  cases hm : unmark E with
  | none => simp
  | some raw =>
    cases hh : header raw with
    | none => simp [hh]
    | some p =>
      obtain ⟨q,body⟩ := p
      have he := unmark_exact hm
      have hr := header_exact hh
      have hlen : E.length=q+body.length+2 := by rw [he,hr]; simp [mark]; omega
      simp [hh]
      split <;> omega

theorem traceMachine_q_le (k : Kind) (E : Bits) :
    codeQ (traceMachine k E) ≤ E.length+1 := by
  cases h : parseMarked k E with
  | none => simpa [traceMachine,h,codeQ] using traceQ_le E
  | some C =>
    have hlen := parseMarked_length h
    simp [traceMachine,h,codeQ]
    omega

/-- A concrete fixed quadratic bound, valid for every accepted packed word
including invalid-table/default-rank histories. No hidden huge padding:
the decoder exactness forces the precise size. -/
theorem checked_packed_length_bound {k : Kind} {E F w : Bits} {T : Nat}
    (h : checkPackedTrace k E F T w=true) :
    w.length≤21*(E.length+F.length+T+4)^2 := by
  cases hf : unmark F with
  | none => simp [checkPackedTrace,hf] at h
  | some raw =>
    obtain ⟨R,Z,hg,he,_⟩ := (checkPacked_exact hf).mp h
    rw [he,packTrace_length hg]
    let B := E.length+F.length+T+4
    let q := codeQ (traceMachine k E)
    let n := raw.length
    have hq : q+2≤B := by have := traceMachine_q_le k E; dsimp [q,B]; omega
    have hraw : F.length=raw.length+1 := by rw [unmark_exact hf]; simp [mark]
    have hn : n+2≤B := by dsimp [n,B]; omega
    have ht : T+1≤B := by dsimp [B]; omega
    have hb : width q≤B := by
      have hlog := Nat.log2_le_self (q+1)
      unfold width
      omega
    have hK : 3*tapes k ≤ 15 := by cases k <;> decide
    have ho : outWidth k T ≤ B := by cases k <;> simp [outWidth,ht]
    have hwork : (3*tapes k)*(T+1) ≤ 15*B := Nat.mul_le_mul hK ht
    have hout : 2*outWidth k T ≤ 2*B := Nat.mul_le_mul_left _ ho
    have hrow : q+2+(n+2)+(3*tapes k)*(T+1)+2*outWidth k T≤19*B := by omega
    have hrank : (q+2)*width q≤B*B := Nat.mul_le_mul hq hb
    have hrows : (T+1)*(q+2+(n+2)+(3*tapes k)*(T+1)+2*outWidth k T)≤19*(B*B) := by
      have hh := Nat.mul_le_mul ht hrow
      rw [Nat.mul_comm B (19*B)] at hh
      simpa only [Nat.mul_assoc] using hh
    have h1 : 1≤B*B := Nat.mul_le_mul (show 1≤B by dsimp [B];omega) (show 1≤B by dsimp [B];omega)
    change (q+2)*width q+(T+1)*(q+2+(n+2)+(3*tapes k)*(T+1)+2*outWidth k T)+1≤21*B^2
    rw [Nat.pow_two]
    omega

end Native


namespace Native

/-- Truncate only unused tape suffix cells. State, all heads, and actual
append-only output are retained verbatim. -/
def restrictConfig (t : Nat) (c : Config) : Config :=
  {c with workCells := c.workCells.map (List.take (t+1))}

theorem getD_take {α : Type} (xs : List α) (d : α) {i n : Nat} (hi : i<n) :
    (xs.take n).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD,hi]

theorem restrict_cell (t j : Nat) (c : Config) :
    (restrictConfig t c).workCells.getD j [] = (c.workCells.getD j []).take (t+1) := by
  simp [restrictConfig,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases c.workCells[j]? <;> rfl

theorem restrict_initial {k : Kind} {M : Option Code} {t T : Nat} (ht : t≤T) :
    restrictConfig t (initial k M T) = initial k M t := by
  simp [restrictConfig,initial,List.map_replicate,List.take_replicate,Nat.min_eq_left (show t+1≤T+1 by omega)]

theorem restrict_scan {k : Kind} {t : Nat} {c : Config}
    (hh : ∀ j, j<tapes k → c.workHeads.getD j 0≤t) :
    scannedWork k (restrictConfig t c) = scannedWork k c := by
  unfold scannedWork
  apply List.map_congr_left
  intro j hj
  rw [restrict_cell]
  change ((c.workCells.getD j []).take (t+1)).getD (c.workHeads.getD j 0) 0 =
    (c.workCells.getD j []).getD (c.workHeads.getD j 0) 0
  exact getD_take _ _ (by have := hh j (List.mem_range.mp hj); omega)

theorem restrict_rule {k : Kind} {t : Nat} {c : Config} {C : Code} {F : Bits}
    (hh : ∀ j, j<tapes k → c.workHeads.getD j 0≤t) :
    actualRule k C F (restrictConfig t c) = actualRule k C F c := by
  unfold actualRule
  rw [restrict_scan hh]
  rfl

theorem restrict_applyRow (k : Kind) (F : Bits) (t : Nat) (c : Config) (r : Row) :
    restrictConfig t (applyRow k F c r)=applyRow k F (restrictConfig t c) r := by
  unfold restrictConfig applyRow
  simp [List.map_map,List.take_set]
  intro j _
  cases c.workCells[j]? <;> rfl

/-- Finite horizon projection commutes with the real transition whenever
the read heads are retained; write projection follows exactly List.take_set.
No assumed run at the smaller horizon. -/
theorem restrict_step {k : Kind} {M : Option Code} {F : Bits} {t : Nat} {c : Config}
    (hh : ∀ j, j<tapes k → c.workHeads.getD j 0≤t) :
    restrictConfig t (step k M F c)=step k M F (restrictConfig t c) := by
  cases M with
  | none => rfl
  | some C =>
    by_cases h : c.state<C.q
    · have hr : (restrictConfig t c).state<C.q := h
      simp only [step,h,if_true,hr,restrict_rule hh,restrict_applyRow]
    · have hr : ¬(restrictConfig t c).state<C.q := h
      simp [step,h,hr]

theorem chain_take (f : Config→Config) (Z : List Config) (t : Nat)
    (h : Chain f Z) : Chain f (Z.take t) := by
  induction Z generalizing t with
  | nil => simp [Chain]
  | cons a as ih =>
    cases t with
    | zero => trivial
    | succ t =>
      cases as with
      | nil => cases t <;> trivial
      | cons b bs =>
        cases t with
        | zero => trivial
        | succ t =>
          have h' : b=f a ∧ Chain f (b::bs) := h
          exact ⟨h'.1,ih (t+1) h'.2⟩

theorem chain_map_commutes (f g r : Config→Config) (Z : List Config)
    (h : Chain f Z) (hc : ∀ c∈Z,r (f c)=g (r c)) : Chain g (Z.map r) := by
  induction Z with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs =>
      have h' : b=f a ∧ Chain f (b::bs) := h
      have he : r b=g (r a) := by rw [h'.1,hc a (by simp)]
      exact ⟨he,ih h'.2 (fun c hmem=>hc c (by simp [hmem]))⟩

def projectRows (t : Nat) (Z : List Config) : List Config :=
  (Z.take (t+1)).map (restrictConfig t)

theorem checked_trace_project {k : Kind} {E F : Bits} {M : Option Code} {T t : Nat}
    {Z : List Config} (hp : parseMarked k E=M) (ht : t≤T)
    (hz : checkRows k M F T Z=true) :
    checkRows k M F t (projectRows t Z)=true := by
  obtain ⟨hl,h0,hc⟩ := (checkRows_exact k M F T Z).mp hz
  apply (checkRows_exact k M F t _).mpr
  refine ⟨?_,?_,?_⟩
  · simp [projectRows,List.length_take,hl,Nat.min_eq_left (show t+1≤T+1 by omega)]
  · simp [projectRows,List.head?_map,List.head?_take,h0,restrict_initial ht]
  · apply chain_map_commutes _ _ _ _ (chain_take _ _ _ hc)
    intro c hc'
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc'
    rw [List.getElem?_take] at hi
    split at hi
    · rename_i hi'
      have hit : i≤t := by omega
      have he : Z.getD i (initial k M T)=c := by simp [List.getD_eq_getElem?_getD,hi]
      have hv := checked_trace_inv hp hz i (by omega)
      rw [he] at hv
      have hh : ∀ j, j<tapes k → c.workHeads.getD j 0≤t := by
        intro j hj
        obtain ⟨_,_,hlen,hheads,_,_,_⟩ := hv
        have hm : c.workHeads.getD j 0∈c.workHeads :=
          getD_mem (show j<c.workHeads.length by omega)
        exact Nat.le_trans (hheads _ hm) hit
      exact restrict_step hh
    · contradiction

/-- A packed prefix is constructed using only existing rows, truncating
the tape layout and repacking; the missing future is never reconstructed. -/
def projectPacked (k : Kind) (E F : Bits) (T t : Nat) (w : Bits) : Option Bits := do
  let raw ← unmark F
  let q := codeQ (traceMachine k E)
  let (_,rows) ← unpackTrace k q raw.length T w
  let cs ← decodeList (decodeWire k q raw.length T) rows
  pure (packTrace k q raw.length t (rankRows q)
      ((projectRows t cs).map (encodeWire k q raw.length t)))

theorem checked_packed_project_valid {k : Kind} {E F w : Bits} {C : Code} {t T : Nat}
    (hp : parseMarked k E=some C) (ht : t≤T)
    (hw : checkPackedTrace k E F T w=true) :
    ∃ v, projectPacked k E F T t w=some v ∧ checkPackedTrace k E F t v=true := by
  cases hf : unmark F with
  | none => simp [checkPackedTrace,hf] at hw
  | some raw =>
    have hm := traceMachine_valid hp
    obtain ⟨R,Z,hgood,he,hz⟩ := (checkPacked_exact hf).mp hw
    have hu := unpackTrace_exact.mpr ⟨hgood,he⟩
    obtain ⟨_,cs,hdec,hsem⟩ := (wireTrace_exact hf).mp hz
    rw [hm] at hu hdec hsem
    have hrows : checkRows k (some C) raw T cs=true :=
      (checkRows_exact _ _ _ _ _).mpr hsem
    have hproject := checked_trace_project hp ht hrows
    refine ⟨packTrace k C.q raw.length t (rankRows C.q)
      ((projectRows t cs).map (encodeWire k C.q raw.length t)),?_,?_⟩
    · simp only [codeQ] at hu hdec
      simp [projectPacked,hf,hm,hu,hdec,codeQ]
    · rw [unmark_exact hf]
      exact checked_packed_roundtrip_valid hp hproject
end Native


namespace Native

/-- A horizon expansion adds one genuine blank cell per work tape.
It changes no state, head, or output of an existing configuration. -/
def widenConfig (c : Config) : Config :=
  {c with workCells := c.workCells.map (fun xs=>xs++[0])}

theorem widen_cell {c : Config} {j : Nat} (hj : j<c.workCells.length) :
    (widenConfig c).workCells.getD j []=(c.workCells.getD j [])++[0] := by
  simp [widenConfig,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

theorem widen_initial (k : Kind) (M : Option Code) (T : Nat) :
    widenConfig (initial k M T)=initial k M (T+1) := by
  simp [widenConfig,initial,List.map_replicate,List.replicate_succ']

theorem widen_scan {k : Kind} {c : Config}
    (hh : ∀ j, j<tapes k →
      j<c.workCells.length ∧ c.workHeads.getD j 0<(c.workCells.getD j []).length) :
    scannedWork k (widenConfig c)=scannedWork k c := by
  unfold scannedWork
  apply List.map_congr_left
  intro j hj
  obtain ⟨hj',hread⟩ := hh j (List.mem_range.mp hj)
  rw [widen_cell hj']
  change ((c.workCells.getD j [])++[0]).getD (c.workHeads.getD j 0) 0 =
    (c.workCells.getD j []).getD (c.workHeads.getD j 0) 0
  simp only [List.getD_eq_getElem?_getD] at hread ⊢
  rw [List.getElem?_append_left hread]

theorem widen_rule {k : Kind} {c : Config} {C : Code} {F : Bits}
    (hh : ∀ j, j<tapes k →
      j<c.workCells.length ∧ c.workHeads.getD j 0<(c.workCells.getD j []).length) :
    actualRule k C F (widenConfig c)=actualRule k C F c := by
  unfold actualRule
  rw [widen_scan hh]
  rfl

theorem widen_applyRow {k : Kind} {F : Bits} {c : Config} {r : Row}
    (hh : ∀ j, j<tapes k →
      j<c.workCells.length ∧ c.workHeads.getD j 0<(c.workCells.getD j []).length) :
    widenConfig (applyRow k F c r)=applyRow k F (widenConfig c) r := by
  unfold applyRow widenConfig
  simp [List.map_map]
  intro j hj
  obtain ⟨hji,hread⟩ := hh j hj
  have hc : c.workCells[j]?.isSome=true := by
    rw [List.getElem?_eq_getElem hji]; rfl
  cases he : c.workCells[j]? with
  | none => simp [he] at hc
  | some xs =>
    simp [he] at hread
    simp [List.set_append_left _ _ hread]

theorem widen_step {k : Kind} {M : Option Code} {F : Bits} {c : Config}
    (hh : ∀ j, j<tapes k →
      j<c.workCells.length ∧ c.workHeads.getD j 0<(c.workCells.getD j []).length) :
    widenConfig (step k M F c)=step k M F (widenConfig c) := by
  cases M with
  | none => rfl
  | some C =>
    by_cases h : c.state<C.q
    · have hr : (widenConfig c).state<C.q := h
      simp only [step,h,if_true,hr,widen_rule hh,widen_applyRow hh]
    · have hr : ¬(widenConfig c).state<C.q := h
      simp [step,h,hr]

theorem chain_append_last (f : Config→Config) (Z : List Config) (d : Config)
    (h : Chain f Z) (hn : Z≠[]) :
    Chain f (Z++[f (Z.getLastD d)]) := by
  induction Z generalizing d with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => simp [Chain]
    | cons b bs =>
      have h' : b=f a ∧ Chain f (b::bs) := h
      have ht := ih a h'.2 (by simp)
      rw [List.getLastD_cons]
      exact ⟨h'.1,ht⟩

def extendRows (k : Kind) (M : Option Code) (F : Bits) (T : Nat) (Z : List Config) :
    List Config :=
  let cs := Z.map widenConfig
  cs ++ [step k M F (cs.getLastD (initial k M (T+1)))]

/-- The constructive one-row extension needed by the appointment proof:
given a supplied complete trace through T, copy its rows with one blank
cell added, compute exactly one next row, and check the resulting trace.
No arbitrary fresh T+1 simulation is used. -/
theorem checked_trace_extend_one {k : Kind} {E F : Bits} {M : Option Code}
    {T : Nat} {Z : List Config} (hp : parseMarked k E=M)
    (hz : checkRows k M F T Z=true) :
    checkRows k M F (T+1) (extendRows k M F T Z)=true := by
  obtain ⟨hl,h0,hc⟩ := (checkRows_exact k M F T Z).mp hz
  have hwide : Chain (step k M F) (Z.map widenConfig) := by
    apply chain_map_commutes _ _ _ _ hc
    intro c hmem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hmem
    have hi' : i<Z.length := by obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.mp hi; exact hh
    have he : Z.getD i (initial k M T)=c := by simp [List.getD_eq_getElem?_getD,hi]
    have hit : i≤T := by omega
    have hv := checked_trace_inv hp hz i hit
    rw [he] at hv
    apply widen_step
    intro j hj
    obtain ⟨_,_,hhead,hbound,hcells,hval,_⟩ := hv
    have hm : c.workHeads.getD j 0∈c.workHeads :=
      getD_mem (show j<c.workHeads.length by omega)
    have hcell : c.workCells.getD j []∈c.workCells :=
      getD_mem (show j<c.workCells.length by omega)
    have hhb := hbound _ hm
    have hlen := (hval _ hcell).1
    exact ⟨by omega,by omega⟩
  apply (checkRows_exact k M F (T+1) _).mpr
  refine ⟨?_,?_,?_⟩
  · simp [extendRows,hl]
  · simp [extendRows,List.head?_append,List.head?_map,h0,widen_initial]
  · exact chain_append_last _ _ _ hwide (by intro h; have := congrArg List.length h; simp [hl] at this)

end Native


namespace Native

theorem checked_trace_common_prefix {k : Kind} {E F : Bits} {M : Option Code}
    {T t : Nat} {Z Zsmall : List Config} (hp : parseMarked k E=M)
    (ht : t≤T) (hz : checkRows k M F T Z=true)
    (hs : checkRows k M F t Zsmall=true) :
    Zsmall=projectRows t Z :=
  checkRows_unique hs (checked_trace_project hp ht hz)

/-- Extend one existing packed witness to the next time only by widening
the represented tape rows, appending one concrete next row and encoding. -/
def extendPacked (k : Kind) (E F : Bits) (T : Nat) (w : Bits) : Option Bits := do
  let raw ← unmark F
  let M := traceMachine k E
  let q := codeQ M
  let (_,rows) ← unpackTrace k q raw.length T w
  let cs ← decodeList (decodeWire k q raw.length T) rows
  pure (packTrace k q raw.length (T+1) (rankRows q)
      ((extendRows k M raw T cs).map (encodeWire k q raw.length (T+1))))

theorem checked_packed_extend_valid {k : Kind} {E F w : Bits} {C : Code} {T : Nat}
    (hp : parseMarked k E=some C)
    (hw : checkPackedTrace k E F T w=true) :
    ∃ v, extendPacked k E F T w=some v ∧ checkPackedTrace k E F (T+1) v=true := by
  cases hf : unmark F with
  | none => simp [checkPackedTrace,hf] at hw
  | some raw =>
    have hm := traceMachine_valid hp
    obtain ⟨R,Z,hgood,he,hz⟩ := (checkPacked_exact hf).mp hw
    have hu := unpackTrace_exact.mpr ⟨hgood,he⟩
    obtain ⟨_,cs,hdec,hsem⟩ := (wireTrace_exact hf).mp hz
    rw [hm] at hu hdec hsem
    have hrows : checkRows k (some C) raw T cs=true :=
      (checkRows_exact _ _ _ _ _).mpr hsem
    have hext := checked_trace_extend_one hp hrows
    refine ⟨packTrace k C.q raw.length (T+1) (rankRows C.q)
      ((extendRows k (some C) raw T cs).map (encodeWire k C.q raw.length (T+1))),?_,?_⟩
    · simp only [codeQ] at hu hdec
      simp [extendPacked,hf,hm,hu,hdec,codeQ]
    · rw [unmark_exact hf]
      exact checked_packed_roundtrip_valid hp hext

/- Computational controls (not additional proof declarations):
pack a concrete search trace, decode/check, project to time zero,
and extend to time two without simulating the old rows anew. -/
#eval let k := Kind.search
      let E := testCode k 1 2
      let F := mark []
      let M := traceMachine k E
      let cs := makeChain (step k M []) (initial k M 1) 1
      let w := packTrace k (codeQ M) 0 1 (rankRows (codeQ M))
        (cs.map (encodeWire k (codeQ M) 0 1))
      (w.length,checkPackedTrace k E F 1 w,
        (projectPacked k E F 1 0 w).map (checkPackedTrace k E F 0),
        (extendPacked k E F 1 w).map (checkPackedTrace k E F 2))

end Native


namespace Native

def clockCodec (τ d : Nat) : Codec (List Bits) :=
  listCodec (bitsCodec (τ+1)) (d+1)

def packClock (τ d : Nat) (W : List Bits) : Bits :=
  mark ((clockCodec τ d).encode W)

def unpackClock (τ d : Nat) (w : Bits) : Option (List Bits) :=
  (unmark w).bind (clockCodec τ d).decode

def checkClockVals (b τ d : Nat) (vs : List Nat) : Bool :=
  decide (vs.length=d+1) && decide (vs.getD 0 0=1) &&
    (List.range d).all (fun i=>decide (vs.getD (i+1) 0=min τ (b*vs.getD i 0))) &&
    decide (vs.getD d 0=τ)

theorem checkClockVals_exact (b τ d : Nat) (vs : List Nat) :
    checkClockVals b τ d vs=true ↔
    vs.length=d+1 ∧ ClockCert b τ d (fun i=>vs.getD i 0) := by
  simp [checkClockVals,ClockCert,Bool.and_eq_true,List.all_eq_true,List.mem_range,and_assoc]

def checkPackedClock (b τ d : Nat) (w : Bits) : Bool :=
  match unpackClock τ d w with
  | none => false
  | some W =>
    match decodeList (decodeHot (τ+1)) W with
    | none => false
    | some vs => checkClockVals b τ d vs

theorem packedClock_sound {b τ d : Nat} {w : Bits}
    (hb : 1≤b) (ht : 1≤τ) (h : checkPackedClock b τ d w=true) :
    τ≤b^d := by
  unfold checkPackedClock at h
  cases hp : unpackClock τ d w with
  | none => simp [hp] at h
  | some W =>
    cases hv : decodeList (decodeHot (τ+1)) W with
    | none => simp [hp,hv] at h
    | some vs =>
      have hcheck : checkClockVals b τ d vs=true := by simpa [hp,hv] using h
      have hcert := (checkClockVals_exact b τ d vs).mp hcheck
      exact (clock_cert_iff b τ d hb ht).mp ⟨_,hcert.2⟩

theorem packedClock_exists {b τ d : Nat} (hb : 1≤b) (ht : 1≤τ) (h : τ≤b^d) :
    ∃ w, checkPackedClock b τ d w=true := by
  let vs := (List.range (d+1)).map (capped b τ)
  let W := vs.map (oneHot (τ+1))
  have hv : ∀ i, i≤d → vs.getD i 0=capped b τ i := by
    intro i hi
    simp [vs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega : i<d+1)]
  have hg : (clockCodec τ d).good W := by
    unfold clockCodec
    rw [listCodec_good]
    constructor
    · simp [W,vs]
    · intro w hw
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hw
      rw [← he]
      exact oneHot_length _ _
  have hd : decodeList (decodeHot (τ+1)) W=some vs := by
    apply decodeList_map
    intro a ha
    obtain ⟨i,_,he⟩ := List.mem_map.mp ha
    have hh := capped_eq b τ i hb ht
    have hm := Nat.min_le_left τ (b^i)
    exact decodeHot_exact.mpr ⟨by omega,rfl⟩
  have hc : ClockCert b τ d (fun i=>vs.getD i 0) := by
    constructor
    · change vs.getD 0 0=1
      rw [hv _ (by omega)]
      rfl
    constructor
    · intro i hi
      change vs.getD (i+1) 0=min τ (b*vs.getD i 0)
      rw [hv _ (by omega),hv _ (by omega)]
      rfl
    · change vs.getD d 0=τ
      rw [hv _ (by omega)]
      exact (capped_clock_iff b τ d hb ht).mpr h
  have hu : unpackClock τ d (packClock τ d W)=some W := by
    simp [unpackClock,packClock,unmark_mark,((clockCodec τ d).exact_decode _ _).mpr ⟨hg,rfl⟩]
  refine ⟨packClock τ d W,?_⟩
  simp [checkPackedClock,hu,hd,(checkClockVals_exact _ _ _ _).mpr ⟨by simp [vs],hc⟩]

theorem packedClock_iff (b τ d : Nat) (hb : 1≤b) (ht : 1≤τ) :
    (∃ w,checkPackedClock b τ d w=true) ↔ τ≤b^d :=
  ⟨fun ⟨_,h⟩=>packedClock_sound hb ht h,packedClock_exists hb ht⟩

theorem packedClock_length {b τ d : Nat} {w : Bits}
    (h : checkPackedClock b τ d w=true) :
    w.length=(d+1)*(τ+1)+1 := by
  unfold checkPackedClock at h
  cases hp : unpackClock τ d w with
  | none => simp [hp] at h
  | some W =>
    unfold unpackClock at hp
    cases hm : unmark w with
    | none => simp [hm] at hp
    | some raw =>
      have hr : (clockCodec τ d).decode raw=some W := by simpa [hm] using hp
      obtain ⟨hg,he⟩ := ((clockCodec τ d).exact_decode _ _).mp hr
      rw [unmark_exact hm,← he]
      simp only [mark,List.length_append,List.length_singleton]
      rw [(clockCodec τ d).encode_size _ hg]
      simp [clockCodec,listCodec_size,bitsCodec]

end Native

end PaperI

/- Axiom audit for every proved public theorem. -/
#print axioms PaperI.trace_unique
#print axioms PaperI.trace_truncate
#print axioms PaperI.trace_extend
#print axioms PaperI.first_terminal_unique
#print axioms PaperI.min_mul_cap
#print axioms PaperI.capped_eq
#print axioms PaperI.capped_clock_iff
#print axioms PaperI.clock_cert_iff
#print axioms PaperI.boundary_exists
#print axioms PaperI.appointment_refutation
#print axioms PaperI.finite_appointments
#print axioms PaperI.run_unique
#print axioms PaperI.dfa_splice
#print axioms PaperI.splice_terminal
#print axioms PaperI.horizon_standard_duality
#print axioms PaperI.aparse_length
#print axioms PaperI.aparse_complete
#print axioms PaperI.gparse_iff
#print axioms PaperI.gparse_horizon
#print axioms PaperI.next_power
#print axioms PaperI.no_power_between
#print axioms PaperI.power_language_no_once_pump
#print axioms PaperI.visible_pump_forces_exponentiation
#print axioms PaperI.finite_correct_impossible
#print axioms PaperI.residue_bound
#print axioms PaperI.residue_step
#print axioms PaperI.residue_final
#print axioms PaperI.cyclic_dfa_correct
#print axioms PaperI.product_prefix_extract
#print axioms PaperI.product_error_extract
#print axioms PaperI.modular_prefix_init
#print axioms PaperI.modular_prefix_extend
#print axioms PaperI.residue_convolution

#print axioms PaperI.finite_error_bound
#print axioms PaperI.horizon_arbitrarily_large

/- Concrete native layer axiom audit. -/
#print axioms PaperI.Native.search_scans
#print axioms PaperI.Native.decision_scans
#print axioms PaperI.Native.unmark_mark
#print axioms PaperI.Native.unmark_exact
#print axioms PaperI.Native.empty_marker_invalid
#print axioms PaperI.Native.header_write
#print axioms PaperI.Native.header_exact
#print axioms PaperI.Native.beBits_length
#print axioms PaperI.Native.beValue_bound
#print axioms PaperI.Native.beBits_value
#print axioms PaperI.Native.width_bound
#print axioms PaperI.Native.width_lower
#print axioms PaperI.Native.rankRows_ok
#print axioms PaperI.Native.rank_forces_width
#print axioms PaperI.Native.rowFrom_length
#print axioms PaperI.Native.rowOK_iff
#print axioms PaperI.Native.parseRaw_exact
#print axioms PaperI.Native.parseMarked_exact
#print axioms PaperI.Native.parseMarked_length
#print axioms PaperI.Native.parseMarked_rows
#print axioms PaperI.Native.parseMarked_rank
#print axioms PaperI.Native.scanCode_bound
#print axioms PaperI.Native.rowIndex_bound
#print axioms PaperI.Native.invalid_frozen
#print axioms PaperI.Native.terminal_frozen
#print axioms PaperI.Native.origin_initial
#print axioms PaperI.Native.inputSymbol_bound
#print axioms PaperI.Native.moveHead_unit
#print axioms PaperI.Native.moveHead_left_boundary
#print axioms PaperI.Native.moveInput_right_boundary
#print axioms PaperI.Native.moveInput_bound
#print axioms PaperI.Native.appendAction_length
#print axioms PaperI.Native.step_append_only
#print axioms PaperI.Native.decision_no_output
#print axioms PaperI.Native.terminal_append_is_actual
#print axioms PaperI.Native.actualRule_member
#print axioms PaperI.Native.actualRule_legal
#print axioms PaperI.Native.chain_check_exact
#print axioms PaperI.Native.checkRows_exact
#print axioms PaperI.Native.chain_unique
#print axioms PaperI.Native.checkRows_unique
#print axioms PaperI.Native.makeChain_length
#print axioms PaperI.Native.makeChain_head
#print axioms PaperI.Native.makeChain_valid
#print axioms PaperI.Native.concrete_trace_exists
#print axioms PaperI.Native.term_clock_exact
#print axioms PaperI.Native.getD_mem
#print axioms PaperI.Native.valid_getD
#print axioms PaperI.Native.valid_set
#print axioms PaperI.Native.initial_inv
#print axioms PaperI.Native.inv_mono
#print axioms PaperI.Native.inv_scanned
#print axioms PaperI.Native.inv_applyRow
#print axioms PaperI.Native.inv_step
#print axioms PaperI.Native.chain_inv
#print axioms PaperI.Native.checked_trace_inv
#print axioms PaperI.Native.one_cell_write
#print axioms PaperI.Native.oneHot_length
#print axioms PaperI.Native.oneHot_get
#print axioms PaperI.Native.oneHot_findIdx
#print axioms PaperI.Native.decodeHot_exact
#print axioms PaperI.Native.decodeTrit_encode
#print axioms PaperI.Native.decodeList_map
#print axioms PaperI.Native.decodeWire_encode
#print axioms PaperI.Native.checkRank_exact
#print axioms PaperI.Native.traceMachine_valid
#print axioms PaperI.Native.traceMachine_invalid
#print axioms PaperI.Native.invalid_machine_initial_freeze
#print axioms PaperI.Native.traceQ_usable
#print axioms PaperI.Native.legal_initial_live
#print axioms PaperI.Native.wireTrace_exact
#print axioms PaperI.Native.decision_chain_empty
#print axioms PaperI.Native.checked_wire_roundtrip_valid
#print axioms PaperI.Native.actual_wire_trace_exists
#print axioms PaperI.Native.wireClock_exact

/- Third-pass packed native codec and horizon operations axiom audit. -/
#print axioms PaperI.Native.codec_take_append
#print axioms PaperI.Native.codec_drop_append
#print axioms PaperI.Native.listCodec_size
#print axioms PaperI.Native.listCodec_good
#print axioms PaperI.Native.wireCodec_size
#print axioms PaperI.Native.wireCodec_good
#print axioms PaperI.Native.encodeWire_packable
#print axioms PaperI.Native.unpackTrace_exact
#print axioms PaperI.Native.packedCodec_size
#print axioms PaperI.Native.packTrace_length
#print axioms PaperI.Native.checkPacked_exact
#print axioms PaperI.Native.rankRows_packable
#print axioms PaperI.Native.checked_packed_roundtrip_valid
#print axioms PaperI.Native.actual_packed_trace_exists
#print axioms PaperI.Native.traceQ_le
#print axioms PaperI.Native.traceMachine_q_le
#print axioms PaperI.Native.checked_packed_length_bound
#print axioms PaperI.Native.getD_take
#print axioms PaperI.Native.restrict_cell
#print axioms PaperI.Native.restrict_initial
#print axioms PaperI.Native.restrict_scan
#print axioms PaperI.Native.restrict_rule
#print axioms PaperI.Native.restrict_applyRow
#print axioms PaperI.Native.restrict_step
#print axioms PaperI.Native.chain_take
#print axioms PaperI.Native.chain_map_commutes
#print axioms PaperI.Native.checked_trace_project
#print axioms PaperI.Native.checked_packed_project_valid
#print axioms PaperI.Native.widen_cell
#print axioms PaperI.Native.widen_initial
#print axioms PaperI.Native.widen_scan
#print axioms PaperI.Native.widen_rule
#print axioms PaperI.Native.widen_applyRow
#print axioms PaperI.Native.widen_step
#print axioms PaperI.Native.chain_append_last
#print axioms PaperI.Native.checked_trace_extend_one
#print axioms PaperI.Native.checked_trace_common_prefix
#print axioms PaperI.Native.checked_packed_extend_valid
#print axioms PaperI.Native.checkClockVals_exact
#print axioms PaperI.Native.packedClock_sound
#print axioms PaperI.Native.packedClock_exists
#print axioms PaperI.Native.packedClock_iff
#print axioms PaperI.Native.packedClock_length
