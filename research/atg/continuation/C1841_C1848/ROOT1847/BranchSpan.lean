import Std

namespace BranchSpan

inductive Span {V : Type} (add : V → V → V) (zero : V) (base : V → Prop) : V → Prop where
  | zeroMem : Span add zero base zero
  | generator {x} : base x → Span add zero base x
  | addMem {x y} : Span add zero base x → Span add zero base y → Span add zero base (add x y)

/-- All contractions of members of child spans lie in the span of actual
    pairwise generator contractions. The sets are fixed compatible classes. -/
theorem bilinear_join {V W Z : Type}
    (av : V → V → V) (aw : W → W → W) (az : Z → Z → Z)
    (zv : V) (zw : W) (zz : Z) (A : V → Prop) (B : W → Prop)
    (f : V → W → Z)
    (zeroL : ∀ y, f zv y = zz) (zeroR : ∀ x, f x zw = zz)
    (addL : ∀ x x' y, f (av x x') y = az (f x y) (f x' y))
    (addR : ∀ x y y', f x (aw y y') = az (f x y) (f x y'))
    (x : V) (y : W) (hx : Span av zv A x) (hy : Span aw zw B y) :
    Span az zz (fun z => ∃ a b, A a ∧ B b ∧ f a b = z) (f x y) := by
  induction hx with
  | zeroMem => rw [zeroL]; exact .zeroMem
  | @generator x hAx =>
    induction hy with
    | zeroMem => rw [zeroR]; exact .zeroMem
    | @generator y hBy => exact .generator ⟨x,y,hAx,hBy,rfl⟩
    | @addMem y y' hy hy' ih ih' => rw [addR]; exact .addMem ih ih'
  | @addMem x x' hx hx' ih ih' => rw [addL]; exact .addMem ih ih'

/-- A partial assigned word is a map from literal indices to optional Boolean bits. -/
def merge {I : Type} (a b : I → Option Bool) (i : I) : Option Bool :=
  match a i with
  | some x => some x
  | none => b i

theorem merge_left {I : Type} (a b : I → Option Bool) (i : I) (x : Bool)
    (h : a i = some x) : merge a b i = some x := by simp [merge,h]

theorem merge_right {I : Type} (a b : I → Option Bool) (i : I) (x : Bool)
    (h : b i = some x)
    (agree : ∀ u v, a i = some u → b i = some v → u = v) : merge a b i = some x := by
  cases ha : a i with
  | none => simp [merge,ha,h]
  | some u => have eq := agree u x ha h; simp [merge,ha,eq]

/-- A genuine nonzero root vector cannot be spanned by an empty base. -/
theorem zero_span {V : Type} (add : V → V → V) (zero : V)
    (hzero : add zero zero = zero) (x : V)
    (h : Span add zero (fun _ => False) x) : x = zero := by
  induction h with
  | zeroMem => rfl
  | generator hfalse => exact False.elim hfalse
  | addMem _ _ ih ih' => rw [ih,ih',hzero]

inductive MSpan {R V : Type} (add : V → V → V) (zero : V)
    (smul : R → V → V) (base : V → Prop) : V → Prop where
  | zeroMem : MSpan add zero smul base zero
  | generator {x} : base x → MSpan add zero smul base x
  | addMem {x y} : MSpan add zero smul base x → MSpan add zero smul base y → MSpan add zero smul base (add x y)
  | scalarMem (r : R) {x} : MSpan add zero smul base x → MSpan add zero smul base (smul r x)

/-- Ring-module variant: no division or field required. -/
theorem module_join {R V W Z : Type}
    (av : V → V → V) (aw : W → W → W) (az : Z → Z → Z)
    (sv : R → V → V) (sw : R → W → W) (sz : R → Z → Z)
    (zv : V) (zw : W) (zz : Z) (A : V → Prop) (B : W → Prop)
    (f : V → W → Z)
    (zeroL : ∀ y, f zv y = zz) (zeroR : ∀ x, f x zw = zz)
    (addL : ∀ x x' y, f (av x x') y = az (f x y) (f x' y))
    (addR : ∀ x y y', f x (aw y y') = az (f x y) (f x y'))
    (scaleL : ∀ r x y, f (sv r x) y = sz r (f x y))
    (scaleR : ∀ r x y, f x (sw r y) = sz r (f x y))
    (x : V) (y : W) (hx : MSpan av zv sv A x) (hy : MSpan aw zw sw B y) :
    MSpan az zz sz (fun z => ∃ a b, A a ∧ B b ∧ f a b = z) (f x y) := by
  induction hx with
  | zeroMem => rw [zeroL]; exact .zeroMem
  | @generator x hAx =>
    induction hy with
    | zeroMem => rw [zeroR]; exact .zeroMem
    | @generator y hBy => exact .generator ⟨x,y,hAx,hBy,rfl⟩
    | @addMem y y' hy hy' ih ih' => rw [addR]; exact .addMem ih ih'
    | @scalarMem r y hy ih => rw [scaleR]; exact .scalarMem r ih
  | @addMem x x' hx hx' ih ih' => rw [addL]; exact .addMem ih ih'
  | @scalarMem r x hx ih => rw [scaleL]; exact .scalarMem r ih

#print axioms module_join
#print axioms bilinear_join
#print axioms merge_left
#print axioms merge_right
#print axioms zero_span
end BranchSpan
