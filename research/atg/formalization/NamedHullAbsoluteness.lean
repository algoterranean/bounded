import TwoSortedSemantics

/-!
# Named term hulls: bounded-number absoluteness without number initiality
This is a semantic bridge for Papers I and III. The witness closure needed is
only for finite scoped formulas, and includes counterexamples. It is not
arithmetic initiality and it makes no claim of absolute string quantification.
-/
namespace ATG.TwoSorted
universe u v u' v'

structure HullEmbedding (M : Model.{u,v}) (N : Model.{u',v'}) where
  num : M.Num → N.Num
  str : M.Str → N.Str
  num_injective : ∀ ⦃a b⦄, num a = num b → a = b
  str_injective : ∀ ⦃a b⦄, str a = str b → a = b
  map_zero : num M.zero = N.zero
  map_one : num M.one = N.one
  map_add : ∀ a b, num (M.add a b) = N.add (num a) (num b)
  map_mul : ∀ a b, num (M.mul a b) = N.mul (num a) (num b)
  map_length : ∀ s, num (M.length s) = N.length (str s)
  map_le : ∀ a b, M.le a b ↔ N.le (num a) (num b)
  map_bit : ∀ a s, M.bit a s ↔ N.bit (num a) (str s)

namespace HullEmbedding

variable {M : Model.{u,v}} {N : Model.{u',v'}} (e : HullEmbedding M N)

def nImage (n : NEnv M) : NEnv N := fun i => e.num (n i)
def sImage (s : SEnv M) : SEnv N := fun i => e.str (s i)

theorem push_image (x : M.Num) (n : NEnv M) :
    e.nImage (push x n) = push (e.num x) (e.nImage n) := by
  funext i
  cases i <;> rfl

theorem term_preservation (t : NTerm) (n : NEnv M) (s : SEnv M) :
    e.num (evalTerm M n s t) = evalTerm N (e.nImage n) (e.sImage s) t := by
  induction t with
  | var i => rfl
  | zero => exact e.map_zero
  | one => exact e.map_one
  | add a b ha hb =>
      simp only [evalTerm, e.map_add, ha, hb]
  | mul a b ha hb =>
      simp only [evalTerm, e.map_mul, ha, hb]
  | length i => exact e.map_length (s i)


/-- The witness property with a finite formula scope.
Actual named least-witness functions can satisfy it by closure and their
ambient defining identities. No efficient witness for arbitrary formulas is
assumed; bounded number quantification alone is in the grammar. -/
def WitnessClosed : Prop :=
  ∀ (t : NTerm) (p : Formula) (k l : Nat),
    formulaScoped k l (.someLE t p) →
    ∀ (n : NEnv M) (s : SEnv M),
      Eval N (e.nImage n) (e.sImage s) (.someLE t p) →
      ∃ x : M.Num, N.le (e.num x) (evalTerm N (e.nImage n) (e.sImage s) t) ∧
        Eval N (push (e.num x) (e.nImage n)) (e.sImage s) p

/-- Fixed finite-arity selector interface. A named function of the
finite free tuple can make this condition true. Values outside the finite
scope are supplied only by harmless defaults, never as additional advice. -/
def FiniteSelectorClosed (defaultStr : M.Str) : Prop :=
  ∀ (t : NTerm) (p : Formula) (k l : Nat),
    formulaScoped k l (.someLE t p) →
    ∀ (n : Fin k → M.Num) (s : Fin l → M.Str),
      let nv : NEnv M := fun i => if hi : i < k then n ⟨i,hi⟩ else M.zero
      let sv : SEnv M := fun i => if hi : i < l then s ⟨i,hi⟩ else defaultStr
      Eval N (e.nImage nv) (e.sImage sv) (.someLE t p) →
      ∃ x : M.Num, N.le (e.num x) (evalTerm N (e.nImage nv) (e.sImage sv) t) ∧
        Eval N (push (e.num x) (e.nImage nv)) (e.sImage sv) p

/-- Explicit named scalar functions at finite arity, with the ambient
conditional witness identity and closure under those function symbols.
The ambient default outside scope has no semantic effect on a scoped formula. -/
structure SelectorFamily (defaultStr : N.Str) where
  choose : ∀ (_ : NTerm) (_ : Formula) (k l : Nat),
    (Fin k → N.Num) → (Fin l → N.Str) → N.Num
  correct : ∀ (t : NTerm) (p : Formula) (k l : Nat),
    formulaScoped k l (.someLE t p) →
    ∀ (n : Fin k → N.Num) (s : Fin l → N.Str),
      let nv : NEnv N := fun i => if hi : i < k then n ⟨i,hi⟩ else N.zero
      let sv : SEnv N := fun i => if hi : i < l then s ⟨i,hi⟩ else defaultStr
      Eval N nv sv (.someLE t p) →
      N.le (choose t p k l n s) (evalTerm N nv sv t) ∧
        Eval N (push (choose t p k l n s) nv) sv p

variable {e} in
theorem named_selector_closure (defaultStr : M.Str)
    (w : SelectorFamily (e.str defaultStr))
    (closed : ∀ t p k l (n : Fin k → M.Num) (s : Fin l → M.Str),
      ∃ x : M.Num, e.num x =
        w.choose t p k l (fun i => e.num (n i)) (fun i => e.str (s i))) :
    e.FiniteSelectorClosed defaultStr := by
  intro t p k l hs n s
  dsimp only
  intro h
  let nv : NEnv M := fun i => if hi : i < k then n ⟨i,hi⟩ else M.zero
  let sv : SEnv M := fun i => if hi : i < l then s ⟨i,hi⟩ else defaultStr
  let nn : NEnv N := fun i => if hi : i < k then e.num (n ⟨i,hi⟩) else N.zero
  let sn : SEnv N := fun i => if hi : i < l then e.str (s ⟨i,hi⟩) else e.str defaultStr
  have en : e.nImage nv = nn := by
    funext i
    by_cases hi : i < k <;> simp [nImage, nv, nn, hi, e.map_zero]
  have es : e.sImage sv = sn := by
    funext i
    by_cases hi : i < l <;> simp [sImage, sv, sn, hi]
  change Eval N (e.nImage nv) (e.sImage sv) (.someLE t p) at h
  rw [en,es] at h
  obtain ⟨x,hx⟩ := closed t p k l n s
  have hw := w.correct t p k l hs (fun i => e.num (n i)) (fun i => e.str (s i)) h
  change N.le _ (evalTerm N nn sn t) ∧ Eval N (push _ nn) sn p at hw
  rw [← hx, ← en, ← es] at hw
  exact ⟨x,hw.1,hw.2⟩

theorem finite_selector_suffices (defaultStr : M.Str)
    (hc : e.FiniteSelectorClosed defaultStr) : e.WitnessClosed := by
  intro t p k l hs n s hw
  let nv : NEnv M := fun i => if i < k then n i else M.zero
  let sv : SEnv M := fun i => if i < l then s i else defaultStr
  have hn : Agree k (e.nImage nv) (e.nImage n) := by
    intro i hi
    simp [nImage, nv, hi]
  have hstr : Agree l (e.sImage sv) (e.sImage s) := by
    intro i hi
    simp [sImage, sv, hi]
  have hw' := (formula_local (.someLE t p) hs hn hstr).mpr hw
  obtain ⟨x,hx,hp⟩ := hc t p k l hs (fun i => n i.val) (fun i => s i.val) hw'
  change N.le (e.num x) (evalTerm N (e.nImage nv) (e.sImage sv) t) at hx
  change Eval N (push (e.num x) (e.nImage nv)) (e.sImage sv) p at hp
  refine ⟨x,?_,?_⟩
  · rw [← term_local t hs.1 hn hstr]
    exact hx
  · exact (formula_local p hs.2 (agree_push hn (e.num x)) hstr).mp hp

/-- The displayed finite-scope witness closure suffices for both directions
of bounded absoluteness, even when there are ambient bounded numbers missing
from the hull. -/
theorem bounded_absoluteness (hc : e.WitnessClosed) (p : Formula) :
    ∀ {k l : Nat}, formulaScoped k l p →
    ∀ (n : NEnv M) (s : SEnv M),
    Eval M n s p ↔ Eval N (e.nImage n) (e.sImage s) p := by
  induction p with
  | falsum => intros; rfl
  | truth => intros; rfl
  | eq a b =>
      intro k l hs n s
      change evalTerm M n s a = evalTerm M n s b ↔
        evalTerm N (e.nImage n) (e.sImage s) a = evalTerm N (e.nImage n) (e.sImage s) b
      rw [← e.term_preservation a n s, ← e.term_preservation b n s]
      exact ⟨congrArg e.num, fun h => e.num_injective h⟩
  | strEq i j =>
      intro k l hs n s
      change s i = s j ↔ e.str (s i) = e.str (s j)
      exact ⟨congrArg e.str, fun h => e.str_injective h⟩
  | le a b =>
      intro k l hs n s
      change M.le (evalTerm M n s a) (evalTerm M n s b) ↔
        N.le (evalTerm N (e.nImage n) (e.sImage s) a) (evalTerm N (e.nImage n) (e.sImage s) b)
      rw [← e.term_preservation a n s, ← e.term_preservation b n s]
      exact e.map_le _ _
  | bit a j =>
      intro k l hs n s
      change M.bit (evalTerm M n s a) (s j) ↔
        N.bit (evalTerm N (e.nImage n) (e.sImage s) a) (e.str (s j))
      rw [← e.term_preservation a n s]
      exact e.map_bit _ _
  | not p hp =>
      intro k l hs n s
      simp only [Eval, hp hs n s]
  | and p q hp hq =>
      intro k l hs n s
      simp only [Eval, hp hs.1 n s, hq hs.2 n s]
  | or p q hp hq =>
      intro k l hs n s
      simp only [Eval, hp hs.1 n s, hq hs.2 n s]
  | implies p q hp hq =>
      intro k l hs n s
      simp only [Eval, hp hs.1 n s, hq hs.2 n s]

  | allLE t p hp =>
      intro k l hs n s
      simp only [Eval, ← e.term_preservation t n s]
      constructor
      · intro h y hy
        by_cases hn : Eval N (push y (e.nImage n)) (e.sImage s) p
        · exact hn
        · exfalso
          have hcounter : Eval N (e.nImage n) (e.sImage s) (.someLE t (.not p)) :=
            ⟨y, by simpa only [← e.term_preservation t n s] using hy, hn⟩
          obtain ⟨x,hx,hbad⟩ := hc t (.not p) k l hs n s hcounter
          have hle := (e.map_le x (evalTerm M n s t)).mpr
            (by simpa only [← e.term_preservation t n s] using hx)
          have ht := (hp hs.2 (push x n) s).mp (h x hle)
          rw [e.push_image] at ht
          exact hbad ht
      · intro h x hx
        apply (hp hs.2 (push x n) s).mpr
        rw [e.push_image]
        exact h (e.num x) ((e.map_le x (evalTerm M n s t)).mp hx)
  | someLE t p hp =>
      intro k l hs n s
      simp only [Eval, ← e.term_preservation t n s]
      constructor
      · rintro ⟨x,hx,hbody⟩
        refine ⟨e.num x, (e.map_le x (evalTerm M n s t)).mp hx, ?_⟩
        have h' := (hp hs.2 (push x n) s).mp hbody
        rw [e.push_image] at h'
        exact h'
      · intro h
        have h' : Eval N (e.nImage n) (e.sImage s) (.someLE t p) := by
          simpa only [Eval, ← e.term_preservation t n s] using h
        obtain ⟨x,hx,hbody⟩ := hc t p k l hs n s h'
        refine ⟨x,(e.map_le x (evalTerm M n s t)).mpr
          (by simpa only [← e.term_preservation t n s] using hx), ?_⟩
        apply (hp hs.2 (push x n) s).mpr
        rw [e.push_image]
        exact hbody

theorem universal_descent (hc : e.WitnessClosed) (p : Formula) {k l : Nat}
    (hs : formulaScoped k l p) (h : UniversalTruth N p) : UniversalTruth M p := by
  intro n s
  exact (e.bounded_absoluteness hc p hs n s).mpr (h (e.nImage n) (e.sImage s))

/-- Any represented ambient comprehension string with the checked bound and
bit equations descends to the hull. The comprehension function is supplied
as a closure hypothesis, not inferred from bounded witness selection. -/
theorem comprehension_descent (hc : e.WitnessClosed) (t : NTerm) (p : Formula)
    {k l : Nat} (hs : formulaScoped (k+1) l p)
    (n : NEnv M) (s : SEnv M) (z : M.Str)
    (hlen : N.le (N.length (e.str z)) (evalTerm N (e.nImage n) (e.sImage s) t))
    (hbits : ∀ x : N.Num, N.le x (evalTerm N (e.nImage n) (e.sImage s) t) →
      (N.bit x (e.str z) ↔ Eval N (push x (e.nImage n)) (e.sImage s) p)) :
    M.le (M.length z) (evalTerm M n s t) ∧
      ∀ x : M.Num, M.le x (evalTerm M n s t) →
        (M.bit x z ↔ Eval M (push x n) s p) := by
  constructor
  · apply (e.map_le _ _).mpr
    rw [e.map_length, e.term_preservation]
    exact hlen
  · intro x hx
    rw [e.map_bit]
    have hx' := (e.map_le _ _).mp hx
    rw [e.term_preservation] at hx'
    have h := hbits (e.num x) hx'
    have habs := e.bounded_absoluteness hc p hs (push x n) s
    rw [e.push_image] at habs
    exact h.trans habs.symm

#print axioms HullEmbedding.named_selector_closure
#print axioms HullEmbedding.push_image
#print axioms HullEmbedding.finite_selector_suffices
#print axioms HullEmbedding.term_preservation
#print axioms HullEmbedding.bounded_absoluteness
#print axioms HullEmbedding.universal_descent
#print axioms HullEmbedding.comprehension_descent
end HullEmbedding
end ATG.TwoSorted
