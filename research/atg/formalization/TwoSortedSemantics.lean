import Std
import Std.Tactic

/-!
# Pure bounded-number two-sorted first-order semantics

Standalone language of the common number/string fragment used in the
manuscripts. String variables are free parameters; bounded quantifiers
bind only numbers. A number bound is evaluated before entering its scope.
This is a semantic preservation theorem, not a formalization of any full
bounded arithmetic theory or any proof system.
-/
namespace ATG.TwoSorted
universe u v u' v'

/-- Arbitrary carriers, with no assumed arithmetic or string axioms. -/
structure Model where
  Num : Type u
  Str : Type v
  zero : Num
  one : Num
  add : Num → Num → Num
  mul : Num → Num → Num
  length : Str → Num
  le : Num → Num → Prop
  bit : Num → Str → Prop

/-- Nominal string variables are separate from number variables. -/
inductive NTerm where
  | var : Nat → NTerm
  | zero : NTerm
  | one : NTerm
  | add : NTerm → NTerm → NTerm
  | mul : NTerm → NTerm → NTerm
  | length : Nat → NTerm
  deriving Repr

/-- Index 0 refers to the newest number binder. String indices never shift.
All/some bind a fresh number in their body only. -/
inductive Formula where
  | falsum : Formula
  | truth : Formula
  | eq : NTerm → NTerm → Formula
  | strEq : Nat → Nat → Formula
  | le : NTerm → NTerm → Formula
  | bit : NTerm → Nat → Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | implies : Formula → Formula → Formula
  | allLE : NTerm → Formula → Formula
  | someLE : NTerm → Formula → Formula
  deriving Repr

abbrev NEnv (M : Model) := Nat → M.Num
abbrev SEnv (M : Model) := Nat → M.Str

def push {α : Type u} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def evalTerm (M : Model) (n : NEnv M) (s : SEnv M) : NTerm → M.Num
  | .var i => n i
  | .zero => M.zero
  | .one => M.one
  | .add a b => M.add (evalTerm M n s a) (evalTerm M n s b)
  | .mul a b => M.mul (evalTerm M n s a) (evalTerm M n s b)
  | .length i => M.length (s i)

def Eval (M : Model) (n : NEnv M) (s : SEnv M) : Formula → Prop
  | .falsum => False
  | .truth => True
  | .eq a b => evalTerm M n s a = evalTerm M n s b
  | .strEq i j => s i = s j
  | .le a b => M.le (evalTerm M n s a) (evalTerm M n s b)
  | .bit a j => M.bit (evalTerm M n s a) (s j)
  | .not p => ¬ Eval M n s p
  | .and p q => Eval M n s p ∧ Eval M n s q
  | .or p q => Eval M n s p ∨ Eval M n s q
  | .implies p q => Eval M n s p → Eval M n s q
  | .allLE t p => ∀ x, M.le x (evalTerm M n s t) → Eval M (push x n) s p
  | .someLE t p => ∃ x, M.le x (evalTerm M n s t) ∧ Eval M (push x n) s p

/-- Scope checker for finite free-variable contexts, one length per sort. -/
def termScoped (num str : Nat) : NTerm → Prop
  | .var i => i < num
  | .zero | .one => True
  | .add a b | .mul a b => termScoped num str a ∧ termScoped num str b
  | .length i => i < str

def formulaScoped (num str : Nat) : Formula → Prop
  | .falsum | .truth => True
  | .eq a b | .le a b => termScoped num str a ∧ termScoped num str b
  | .strEq i j => i < str ∧ j < str
  | .bit a j => termScoped num str a ∧ j < str
  | .not p => formulaScoped num str p
  | .and p q | .or p q | .implies p q => formulaScoped num str p ∧ formulaScoped num str q
  | .allLE t p | .someLE t p => termScoped num str t ∧ formulaScoped (num+1) str p

def Agree {α : Type u} (k : Nat) (a b : Nat → α) : Prop :=
  ∀ i, i < k → a i = b i

theorem agree_push {α : Type u} {k : Nat} {a b : Nat → α}
    (h : Agree k a b) (x : α) : Agree (k+1) (push x a) (push x b) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

theorem term_local {M : Model} (t : NTerm) {k l : Nat}
    (h : termScoped k l t) {n n' : NEnv M} {s s' : SEnv M}
    (hn : Agree k n n') (hs : Agree l s s') :
    evalTerm M n s t = evalTerm M n' s' t := by
  induction t with
  | var i => exact hn i h
  | zero => rfl
  | one => rfl
  | add a b ihA ihB =>
      simp only [evalTerm, ihA h.1, ihB h.2]
  | mul a b ihA ihB =>
      simp only [evalTerm, ihA h.1, ihB h.2]
  | length i => exact congrArg M.length (hs i h)

theorem formula_local {M : Model} (p : Formula) :
    ∀ {k l : Nat}, formulaScoped k l p →
      ∀ {n n' : NEnv M} {s s' : SEnv M}, Agree k n n' → Agree l s s' →
        (Eval M n s p ↔ Eval M n' s' p) := by
  induction p with
  | falsum => intros; rfl
  | truth => intros; rfl
  | eq a b =>
      intro k l h n n' s s' hn hs
      simp only [Eval, term_local a h.1 hn hs, term_local b h.2 hn hs]
  | strEq i j =>
      intro k l h n n' s s' hn hs
      simp only [Eval, hs i h.1, hs j h.2]
  | le a b =>
      intro k l h n n' s s' hn hs
      simp only [Eval, term_local a h.1 hn hs, term_local b h.2 hn hs]
  | bit a j =>
      intro k l h n n' s s' hn hs
      simp only [Eval, term_local a h.1 hn hs, hs j h.2]
  | not p ih =>
      intro k l h n n' s s' hn hs
      simp only [Eval, ih h hn hs]
  | and p q ihp ihq =>
      intro k l h n n' s s' hn hs
      simp only [Eval, ihp h.1 hn hs, ihq h.2 hn hs]
  | or p q ihp ihq =>
      intro k l h n n' s s' hn hs
      simp only [Eval, ihp h.1 hn hs, ihq h.2 hn hs]
  | implies p q ihp ihq =>
      intro k l h n n' s s' hn hs
      simp only [Eval, ihp h.1 hn hs, ihq h.2 hn hs]
  | allLE t p ih =>
      intro k l h n n' s s' hn hs
      simp only [Eval, term_local t h.1 hn hs]
      constructor
      · intro hall x hx
        exact (ih h.2 (agree_push hn x) hs).mp (hall x hx)
      · intro hall x hx
        exact (ih h.2 (agree_push hn x) hs).mpr (hall x hx)
  | someLE t p ih =>
      intro k l h n n' s s' hn hs
      simp only [Eval, term_local t h.1 hn hs]
      constructor
      · rintro ⟨x,hx,hb⟩
        exact ⟨x,hx,(ih h.2 (agree_push hn x) hs).mp hb⟩
      · rintro ⟨x,hx,hb⟩
        exact ⟨x,hx,(ih h.2 (agree_push hn x) hs).mpr hb⟩

/-- A substructure embedding that reflects the primitive relations.
The initiality clause is on numbers, rather than on strings. -/
structure InitialEmbedding (M : Model.{u,v}) (N : Model.{u',v'}) where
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
  num_initial : ∀ (a : M.Num) (y : N.Num), N.le y (num a) → ∃ x, num x = y

namespace InitialEmbedding

variable {M : Model.{u,v}} {N : Model.{u',v'}} (e : InitialEmbedding M N)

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

/-- Structural absoluteness for every formula of this grammar,
with arbitrary valuations of its free variables in the smaller model. -/
theorem bounded_absoluteness (p : Formula) :
    ∀ (n : NEnv M) (s : SEnv M),
    Eval M n s p ↔ Eval N (e.nImage n) (e.sImage s) p := by
  induction p with
  | falsum => intros; rfl
  | truth => intros; rfl
  | eq a b =>
      intro n s
      change evalTerm M n s a = evalTerm M n s b ↔
        evalTerm N (e.nImage n) (e.sImage s) a = evalTerm N (e.nImage n) (e.sImage s) b
      rw [← e.term_preservation a n s, ← e.term_preservation b n s]
      exact ⟨congrArg e.num, fun h => e.num_injective h⟩
  | strEq i j =>
      intro n s
      change s i = s j ↔ e.str (s i) = e.str (s j)
      exact ⟨congrArg e.str, fun h => e.str_injective h⟩
  | le a b =>
      intro n s
      change M.le (evalTerm M n s a) (evalTerm M n s b) ↔
        N.le (evalTerm N (e.nImage n) (e.sImage s) a) (evalTerm N (e.nImage n) (e.sImage s) b)
      rw [← e.term_preservation a n s, ← e.term_preservation b n s]
      exact e.map_le _ _
  | bit a j =>
      intro n s
      change M.bit (evalTerm M n s a) (s j) ↔
        N.bit (evalTerm N (e.nImage n) (e.sImage s) a) (e.str (s j))
      rw [← e.term_preservation a n s]
      exact e.map_bit _ _
  | not p hp =>
      intro n s
      simp only [Eval, hp n s]
  | and p q hp hq =>
      intro n s
      simp only [Eval, hp n s, hq n s]
  | or p q hp hq =>
      intro n s
      simp only [Eval, hp n s, hq n s]
  | implies p q hp hq =>
      intro n s
      simp only [Eval, hp n s, hq n s]
  | allLE t p hp =>
      intro n s
      simp only [Eval, ← e.term_preservation t n s]
      constructor
      · intro h y hy
        obtain ⟨x, hx⟩ := e.num_initial (evalTerm M n s t) y hy
        subst y
        have hle := (e.map_le x (evalTerm M n s t)).mpr hy
        have hbody := (hp (push x n) s).mp (h x hle)
        rw [e.push_image] at hbody
        exact hbody
      · intro h x hx
        apply (hp (push x n) s).mpr
        rw [e.push_image]
        exact h (e.num x) ((e.map_le x (evalTerm M n s t)).mp hx)
  | someLE t p hp =>
      intro n s
      simp only [Eval, ← e.term_preservation t n s]
      constructor
      · rintro ⟨x,hx,hbody⟩
        refine ⟨e.num x, (e.map_le x (evalTerm M n s t)).mp hx, ?_⟩
        have h' := (hp (push x n) s).mp hbody
        rw [e.push_image] at h'
        exact h'
      · rintro ⟨y,hy,hbody⟩
        obtain ⟨x,hx⟩ := e.num_initial (evalTerm M n s t) y hy
        subst y
        refine ⟨x,(e.map_le x (evalTerm M n s t)).mpr hy, ?_⟩
        apply (hp (push x n) s).mpr
        rw [e.push_image]
        exact hbody

end InitialEmbedding

/-- Universal closure over all free number/string variables of the given
finite formula. Extraneous coordinates of the environments are immaterial. -/
def UniversalTruth (M : Model) (p : Formula) : Prop :=
  ∀ (n : NEnv M) (s : SEnv M), Eval M n s p

/-- Universal closure over exactly the declared finite free-variable
context; arbitrary defaults are used only outside that context. -/
def FiniteTruth (M : Model) (p : Formula) (k l : Nat) (defaultStr : M.Str) : Prop :=
  ∀ (n : Fin k → M.Num) (s : Fin l → M.Str),
    Eval M (fun i => if h : i < k then n ⟨i,h⟩ else M.zero)
      (fun i => if h : i < l then s ⟨i,h⟩ else defaultStr) p

theorem finite_truth_iff {M : Model} {p : Formula} {k l : Nat}
    (h : formulaScoped k l p) (defaultStr : M.Str) :
    FiniteTruth M p k l defaultStr ↔ UniversalTruth M p := by
  constructor
  · intro hf n s
    have hcase := hf (fun i => n i.val) (fun i => s i.val)
    have hn : Agree k (fun i => if hi : i < k then n i else M.zero) n := by
      intro i hi
      simp [hi]
    have hs : Agree l (fun i => if hi : i < l then s i else defaultStr) s := by
      intro i hi
      simp [hi]
    exact (formula_local p h hn hs).mp hcase
  · intro hu n s
    exact hu _ _

/-- Downward transfer of universal pure bounded-number formulas.
No upward claim for those universal closures. -/
theorem universal_descent {M : Model.{u,v}} {N : Model.{u',v'}}
    (e : InitialEmbedding M N) (p : Formula) (h : UniversalTruth N p) :
    UniversalTruth M p := by
  intro n s
  exact (e.bounded_absoluteness p n s).mpr (h (e.nImage n) (e.sImage s))

/-- Arbitrary collections of such sentences descend memberwise. -/
theorem theory_descent {M : Model.{u,v}} {N : Model.{u',v'}}
    (e : InitialEmbedding M N) (T : Formula → Prop)
    (h : ∀ p, T p → UniversalTruth N p) :
    ∀ p, T p → UniversalTruth M p :=
  fun p hp => universal_descent e p (h p hp)

#print axioms term_local
#print axioms formula_local
#print axioms finite_truth_iff
#print axioms InitialEmbedding.term_preservation
#print axioms InitialEmbedding.bounded_absoluteness
#print axioms universal_descent
#print axioms theory_descent

end ATG.TwoSorted
