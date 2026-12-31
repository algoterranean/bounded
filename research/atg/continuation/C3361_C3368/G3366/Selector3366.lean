import Std
namespace Selector3366

variable {A F W E : Type}
def Good (lenA : A → Nat) (lenF : F → Nat)
    (val : F → W → Bool) (timely : F → Bool) (a : A) : Prop :=
  ∀ f w, lenA a ≤ lenF f → val f w = true → timely f = true

def Hard (lenA : A → Nat) (lenF : F → Nat)
    (val : F → W → Bool) (timely : F → Bool) (a : A) (fw : F × W) : Bool :=
  decide (lenA a ≤ lenF fw.1) && val fw.1 fw.2 && !timely fw.1

theorem not_good_iff (lenA : A → Nat) (lenF : F → Nat)
    (val : F → W → Bool) (timely : F → Bool) (a : A) :
    ¬Good lenA lenF val timely a ↔
      ∃ fw, Hard lenA lenF val timely a fw = true := by
  classical
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hp
    apply hn
    intro f w hl hv
    cases ht : timely f
    · exact False.elim (hp ⟨(f,w),by simp [Hard,hl,hv,ht]⟩)
    · rfl
  · rintro ⟨⟨f,w⟩,hh⟩ hg
    simp only [Hard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hh
    have ht := hg f w hh.1.1 hh.1.2
    simp_all

theorem not_exists_good_iff (lenA : A → Nat) (lenF : F → Nat)
    (val : F → W → Bool) (timely : F → Bool) :
    ¬(∃ a, Good lenA lenF val timely a) ↔
      ∀ a, ∃ fw, Hard lenA lenF val timely a fw = true := by
  simp only [not_exists, not_good_iff]

def firstHit {B : Type} (test : B → Bool) : List B → Option B
  | [] => none
  | x :: xs => if test x then some x else firstHit test xs

theorem firstHit_sound {B : Type} (test : B → Bool) (xs : List B) (x : B)
    (h : firstHit test xs = some x) : test x = true := by
  induction xs with
  | nil => simp [firstHit] at h
  | cons y ys ih =>
      simp only [firstHit] at h
      split at h
      · rename_i hy
        have he : y = x := Option.some.inj h
        subst x
        exact hy
      · exact ih h

theorem firstHit_complete {B : Type} (test : B → Bool) (xs : List B)
    (h : ∃ x ∈ xs, test x = true) :
    ∃ x, firstHit test xs = some x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
      by_cases hy : test y = true
      · exact ⟨y, by simp [firstHit, hy]⟩
      · rcases h with ⟨x,hx,ht⟩
        rcases List.mem_cons.mp hx with he|hm
        · subst x; exact False.elim (hy ht)
        · obtain ⟨z,hz⟩ := ih ⟨x,hm,ht⟩
          exact ⟨z,by simp [firstHit,hy,hz]⟩

theorem finite_selector {B : Type} [Inhabited B]
    (test : A → B → Bool) (terms : A → List B)
    (h : ∀ a, ∃ x ∈ terms a, test a x = true) :
    ∀ a, test a ((firstHit (test a) (terms a)).getD default) = true := by
  intro a
  obtain ⟨x,hx⟩ := firstHit_complete (test a) (terms a) (h a)
  simp only [hx,Option.getD_some]
  exact firstHit_sound (test a) (terms a) x hx

-- An exact signed outcome classification for deterministic bounded execution.
inductive Outcome (W : Type)
  | timeout | no | yes (w : W)

def GoodCode (legal : E → Bool) (val : F → W → Bool)
    (run : E → F → Outcome W) (e : E) : Prop :=
  legal e = true ∧ ∀ f w,
    match run e f with
    | .timeout => False
    | .no => val f w = false
    | .yes z => val f z = true

def BadCode (legal : E → Bool) (val : F → W → Bool)
    (run : E → F → Outcome W) (e : E) (fw : F × W) : Bool :=
  if legal e then
    match run e fw.1 with
    | .timeout => true
    | .no => val fw.1 fw.2
    | .yes z => !val fw.1 z
  else true

theorem not_good_code_iff [Inhabited F] [Inhabited W]
    (legal : E → Bool) (val : F → W → Bool)
    (run : E → F → Outcome W) (e : E) :
    ¬GoodCode legal val run e ↔ ∃ fw, BadCode legal val run e fw = true := by
  classical
  cases hl : legal e
  · simp [GoodCode,BadCode,hl]
  · constructor
    · intro hn
      apply Classical.byContradiction
      intro hp
      apply hn
      constructor
      · exact hl
      · intro f w
        cases hr : run e f with
        | timeout =>
            exact False.elim (hp ⟨(f,w),by simp [BadCode,hl,hr]⟩)
        | no =>
            cases hv : val f w
            · rfl
            · exact False.elim (hp ⟨(f,w),by simp [BadCode,hl,hr,hv]⟩)
        | yes z =>
            cases hv : val f z
            · exact False.elim (hp ⟨(f,w),by simp [BadCode,hl,hr,hv]⟩)
            · exact hv
    · rintro ⟨⟨f,w⟩,h⟩ hg
      have hh := hg.2 f w
      cases hr : run e f <;> simp_all [BadCode]

-- Scaled density estimates, common integer denominator for a finite seed tree.
theorem estimated_child_loss (parent l r el er delta : Nat)
    (hav : l+r=2*parent)
    (hll : l≤el+delta) (hle : el≤l+delta)
    (hrl : r≤er+delta) (hre : er≤r+delta) :
    parent ≤ (if er≤el then l else r)+2*delta := by
  split <;> omega

theorem path_loss (score : Nat → Nat) (delta : Nat)
    (h : ∀ i, score i ≤ score (i+1)+2*delta) (n : Nat) :
    score 0 ≤ score n+n*(2*delta) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.succ_mul]
      have hi := h n
      omega

theorem path_positive (score : Nat → Nat) (delta n : Nat)
    (h : ∀ i, score i ≤ score (i+1)+2*delta)
    (hstart : n*(2*delta)<score 0) :
    0 < score n := by
  have hp := path_loss score delta h n
  omega

theorem planted_failure (bad : Bool) (inverted : Bool)
    (h : bad = false → inverted = true) :
    inverted = false → bad = true := by
  intro hn
  cases hb : bad
  · have := h hb
    simp_all
  · rfl

-- A universal axiom for a checked ordinary term transports the counterexample.
theorem model_selector_refutes {M B : Type}
    (good : M → Prop) (bad : M → B → Prop) (g : M → B)
    (hlocal : ∀ a b, bad a b → ¬good a)
    (haxiom : ∀ a, bad a (g a)) : ¬∃ a,good a := by
  rintro ⟨a,ha⟩
  exact hlocal a (g a) (haxiom a) ha

-- Ordinary decision records may carry a separately supplied YES witness.
-- A planted bit-query avoids a general FP UNSAT test: all assignments of
-- the zero-bit query are false by the injectivity and compiler law.
inductive Sign where
  | timeout | yes | no
  deriving DecidableEq

theorem planted_bit_sound {Challenge Receipt : Type}
    [Inhabited Challenge]
    (val : Challenge → Bool) (bit : Bool)
    (sign : Sign) (q : Challenge → Receipt → Prop)
    (htimeout : ∀ a r, q a r → sign ≠ .timeout)
    (hyes : ∀ a r, q a r → sign = .yes → ∃ w, val w = true)
    (hno : ∀ a r, q a r → sign = .no → val a = false)
    (hzero : ∀ w, val w = true → bit = true)
    (hone : bit = true → ∃ w, val w = true)
    (hD : ∀ a, ∃ r, q a r) :
    sign = (if bit then .yes else .no) := by
  cases hs : sign with
  | timeout =>
    obtain ⟨r,hr⟩ := hD default
    exact False.elim ((htimeout default r hr) hs)
  | yes =>
    obtain ⟨r,hr⟩ := hD default
    obtain ⟨w,hw⟩ := hyes default r hr hs
    have hb := hzero w hw
    simp [hb]
  | no =>
    cases hb : bit with
    | false => rfl
    | true =>
      obtain ⟨w,hw⟩ := hone hb
      obtain ⟨r,hr⟩ := hD w
      have hn := hno w r hr hs
      simp_all

theorem planted_wrong_refutes {Challenge Receipt : Type}
    [Inhabited Challenge] (val : Challenge → Bool) (bit : Bool)
    (sign : Sign) (q : Challenge → Receipt → Prop)
    (htimeout : ∀ a r, q a r → sign ≠ .timeout)
    (hyes : ∀ a r, q a r → sign = .yes → ∃ w, val w = true)
    (hno : ∀ a r, q a r → sign = .no → val a = false)
    (hzero : ∀ w, val w = true → bit = true)
    (hone : bit = true → ∃ w, val w = true)
    (hbad : sign ≠ (if bit then .yes else .no)) :
    ¬∀ a, ∃ r, q a r := by
  intro hD
  exact hbad (planted_bit_sound val bit sign q htimeout hyes hno hzero hone hD)

#print axioms not_good_iff
#print axioms not_exists_good_iff
#print axioms firstHit_sound
#print axioms firstHit_complete
#print axioms finite_selector
#print axioms not_good_code_iff
#print axioms estimated_child_loss
#print axioms path_loss
#print axioms path_positive
#print axioms planted_failure
#print axioms model_selector_refutes
#print axioms planted_bit_sound
#print axioms planted_wrong_refutes
end Selector3366
