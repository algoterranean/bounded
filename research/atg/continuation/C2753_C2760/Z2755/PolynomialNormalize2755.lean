import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Basic

namespace Z2755

variable {U R : Type}

def AnyWin (s : List R → U) (mat : U → R → Prop)
    (pre : List R) : List R → Prop
  | [] => False
  | r::rs => mat (s pre) r ∨ AnyWin s mat (pre++[r]) rs

def AllBad (s : List R → U) (mat : U → R → Prop)
    (pre : List R) : List R → Prop
  | [] => True
  | r::rs => ¬mat (s pre) r ∧ AllBad s mat (pre++[r]) rs

def Paid (b : ℕ → R → Prop) (i : ℕ) : List R → Prop
  | [] => True
  | r::rs => b i r ∧ Paid b (i+1) rs

theorem append_paid (b : ℕ → R → Prop) (i : ℕ)
    (pre : List R) (r : R) (hp : Paid b i pre)
    (hr : b (i+pre.length) r) : Paid b i (pre++[r]) := by
  induction pre generalizing i with
  | nil => simpa [Paid] using hr
  | cons x xs ih =>
    have hp' : b i x ∧ Paid b (i+1) xs := hp
    have hr' : b (i+1+xs.length) r := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr
    exact ⟨hp'.1, ih (i+1) hp'.2 hr'⟩

theorem bad_no_win (s : List R → U) (mat : U → R → Prop)
    (pre path : List R) (hb : AllBad s mat pre path) :
    ¬ AnyWin s mat pre path := by
  induction path generalizing pre with
  | nil => simp [AnyWin]
  | cons r rs ih =>
    intro h
    rcases h with h | h
    · exact hb.1 h
    · exact ih (pre++[r]) hb.2 h

theorem build_bad
    (s : List R → U) (mat : U → R → Prop)
    (B : ℕ → R → Prop) (C : ℕ → U → Prop) (q : ℕ)
    (termBound : ∀ pre, pre.length < q → Paid B 0 pre → C pre.length (s pre))
    (counter : ∀ i, i < q → ∀ u, C i u → ∃ r, B i r ∧ ¬mat u r)
    (remaining : ℕ) (pre : List R) (hlen : pre.length+remaining=q)
    (hp : Paid B 0 pre) :
    ∃ path : List R, path.length=remaining ∧ AllBad s mat pre path := by
  induction remaining generalizing pre with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ k ih =>
    have hlt : pre.length<q := by omega
    obtain ⟨r,hr,hbad⟩ := counter pre.length hlt (s pre) (termBound pre hlt hp)
    have hp' : Paid B 0 (pre++[r]) := append_paid B 0 pre r hp (by simpa using hr)
    have hlen' : (pre++[r]).length+k=q := by simp; omega
    obtain ⟨path,hlenPath,hpBad⟩ := ih (pre++[r]) hlen' hp'
    refine ⟨r::path, ?_, ⟨hbad,hpBad⟩⟩
    simp [hlenPath]

/-- Finite KPT normalization with stage-specific paid reply bounds. -/
theorem kpt_window
    (s : List R → U) (mat : U → R → Prop)
    (B : ℕ → R → Prop) (C : ℕ → U → Prop) (overall : U → Prop) (q : ℕ)
    (termBound : ∀ pre, pre.length < q → Paid B 0 pre → C pre.length (s pre))
    (counterBound : ∀ i, i < q → ∀ u, C i u → (∃ r, ¬mat u r) →
      ∃ r, B i r ∧ ¬mat u r)
    (bound : ∀ i, i < q → ∀ u, C i u → overall u)
    (wins : ∀ path, path.length=q → AnyWin s mat [] path) :
    ∃ u, overall u ∧ ∀ r, mat u r := by
  classical
  by_contra h
  have counter : ∀ i, i < q → ∀ u, C i u → ∃ r, B i r ∧ ¬mat u r := by
    intro i hi u hu
    apply counterBound i hi u hu
    by_contra hn
    apply h
    refine ⟨u, bound i hi u hu, fun r => ?_⟩
    by_contra hm
    exact hn ⟨r,hm⟩
  obtain ⟨path,hp,hbad⟩ := build_bad s mat B C q termBound counter q [] (by simp) trivial
  exact bad_no_win s mat [] path hbad (wins path hp)

/-- One bounded physical stage: q previous words, each at most a^E bits.
    q is paid by the base A, not by an unbounded encoding. -/
theorem source_stage {A q E sum d out : ℕ}
    (hA : 2 ≤ A) (hq : q+1 ≤ A) (hE : 1 ≤ E)
    (hs : sum ≤ q*A^E) (ho : out ≤ (A+sum)^d) :
    out ≤ A^((E+1)*d) := by
  have hAexp : A ≤ A^E := by
    have h := Nat.pow_le_pow_right (by omega : 0 < A) hE
    simpa using h
  have hs' : A+sum ≤ (q+1)*A^E := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hh : (q+1)*A^E ≤ A^(E+1) := by
    rw [pow_succ, Nat.mul_comm (A^E) A]
    exact Nat.mul_le_mul_right _ hq
  rw [pow_mul]
  exact ho.trans (Nat.pow_le_pow_left (hs'.trans hh) d)

/-- Receipt cap update from the standard polynomial verifier. -/
theorem reply_stage {A D e u v : ℕ}
    (hA : 2 ≤ A) (hD : 1 ≤ D) (hu : u ≤ A^D)
    (hv : v ≤ (A+u)^e) : v ≤ A^((D+1)*e) :=
  source_stage (q:=1) hA hA hD (by simpa using hu) hv

theorem max_payment {A d D u : ℕ} (hA : 0 < A) (hd : d ≤ D)
    (hu : u ≤ A^d) : u ≤ A^D :=
  hu.trans (Nat.pow_le_pow_right hA hd)

theorem strict_exponent_slack {n C c s : ℕ}
    (hn : C ≤ n) (h : c+1 ≤ s) :
    C*n^c ≤ n^s := by
  have hh : C*n^c ≤ n^(c+1) := by
    rw [pow_succ, Nat.mul_comm (n^c) n]
    exact Nat.mul_le_mul_right _ hn
  by_cases hz : n=0
  · have hc : C = 0 := by omega
    simp [hc]
  · exact hh.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) h)

/-- Capped physical teacher field: overflow is replaced by the
    fixed dummy; a genuinely accepted capped field is unchanged. -/
def clip [Inhabited R] (len : R → ℕ) (cap : ℕ) (r : R) : R :=
  if len r ≤ cap then r else default

theorem clip_bound [Inhabited R] (len : R → ℕ) (cap : ℕ)
    (hd : len default ≤ cap) (r : R) :
    len (clip len cap r) ≤ cap := by
  unfold clip
  split <;> assumption

theorem clip_keeps_valid [Inhabited R] (len : R → ℕ) (cap : ℕ)
    (valid : R → Prop) (r : R) (hguard : valid r → len r ≤ cap)
    (h : valid r) : valid (clip len cap r) := by
  simp [clip, hguard h, h]

theorem clipped_bad_fields [Inhabited R] [Inhabited U]
    (lp : R → ℕ) (lw : U → ℕ) (P W : ℕ)
    (accept : R → Prop) (falsify : U → Prop) (eligible : Prop)
    (hp : ∀ r, accept r → lp r ≤ P)
    (hw : ∀ u, falsify u → lw u ≤ W)
    (p : R) (w : U)
    (h : ¬(eligible ∧ ¬accept p ∧ ¬falsify w)) :
    ¬(eligible ∧ ¬accept (clip lp P p) ∧ ¬falsify (clip lw W w)) := by
  rintro ⟨he,hpa,hwa⟩
  apply h
  refine ⟨he, fun ha => hpa (clip_keeps_valid lp P accept p (hp p) ha),
    fun hf => hwa (clip_keeps_valid lw W falsify w (hw w) hf)⟩

#print axioms append_paid
#print axioms bad_no_win
#print axioms build_bad
#print axioms kpt_window
#print axioms source_stage
#print axioms reply_stage
#print axioms max_payment
#print axioms strict_exponent_slack
#print axioms clip_bound
#print axioms clip_keeps_valid
#print axioms clipped_bad_fields
end Z2755
