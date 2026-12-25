import Mathlib.ModelTheory.Satisfiability

/-! An actual elementary nonstandard extension of the standard arithmetic
structure via a free ultrafilter over the natural atTop filter and Mathlib Łoś.
This is not merely a set of assumed model-transfer axioms. -/
namespace ATG.NonstandardArithmetic
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped FirstOrder
noncomputable section

inductive ArithFun : ℕ → Type
  | zero : ArithFun 0
  | one : ArithFun 0
  | add : ArithFun 2
  | mul : ArithFun 2

inductive ArithRel : ℕ → Type
  | le : ArithRel 2

def L : Language := ⟨ArithFun, ArithRel⟩

instance natArith : L.Structure ℕ where
  funMap f x := match f with
    | .zero => 0
    | .one => 1
    | .add => x 0 + x 1
    | .mul => x 0 * x 1
  RelMap r x := match r with
    | .le => x 0 ≤ x 1

def U : Ultrafilter ℕ := Ultrafilter.of (Filter.atTop : Filter ℕ)

def M := (U : Filter ℕ).Product (fun _ : ℕ => ℕ)

instance : L.Structure M :=
  FirstOrder.Language.Ultraproduct.structure

instance : Nonempty M := ⟨((fun _ : ℕ => 0) : (U : Filter ℕ).Product (fun _ : ℕ => ℕ))⟩

def ofSeq (f : ℕ → ℕ) : M :=
  (f : (U : Filter ℕ).Product (fun _ : ℕ => ℕ))

def standard (n : ℕ) : M := ofSeq (fun _ => n)
def infinite : M := ofSeq id

/-- Genuine full first-order elementarity, not restricted to the bounded fragment. -/
def elementary : ℕ ↪ₑ[L] M where
  toFun := standard
  map_formula' {n} φ x := by
    change φ.Realize (fun i => ((fun _ : ℕ => x i) :
      (U : Filter ℕ).Product (fun _ : ℕ => ℕ))) ↔ φ.Realize x
    rw [FirstOrder.Language.Ultraproduct.realize_formula_cast]
    simp

theorem realizes_true_sentence (φ : L.Sentence) (h : ℕ ⊨ φ) : M ⊨ φ :=
  (elementary.map_sentence φ).mp h

theorem eventually_above (n : ℕ) : ∀ᶠ i in (U : Filter ℕ), n < i := by
  apply (Filter.Eventually.filter_mono (Ultrafilter.of_le (Filter.atTop : Filter ℕ)))
  exact Filter.eventually_atTop.2 ⟨n+1, fun _ h => by omega⟩

theorem infinite_not_standard (n : ℕ) : infinite ≠ standard n := by
  intro h
  change (↑(id : ℕ → ℕ) : (U : Filter ℕ).Product (fun _ : ℕ => ℕ)) =
    (↑(fun _ : ℕ => n) : (U : Filter ℕ).Product (fun _ : ℕ => ℕ)) at h
  have he : ∀ᶠ i in (U : Filter ℕ), i = n := Quotient.exact h
  have hf : ∀ᶠ i in (U : Filter ℕ), False :=
    (he.and (eventually_above n)).mono fun _ h => by omega
  exact (Filter.eventually_const.mp hf)

def leM (a b : M) : Prop := RelMap (L := L) ArithRel.le ![a,b]

theorem leM_seq (f g : ℕ → ℕ) :
    leM (ofSeq f) (ofSeq g) ↔ ∀ᶠ i in (U : Filter ℕ), f i ≤ g i := by
  change RelMap (L := L) ArithRel.le (fun j : Fin 2 =>
    ((![f,g] j : ℕ → ℕ) : (U : Filter ℕ).Product (fun _ : ℕ => ℕ))) ↔ _
  exact FirstOrder.Language.relMap_quotient_mk' (L := L) ((U : Filter ℕ).productSetoid (fun _ : ℕ => ℕ)) ArithRel.le ![f,g]

theorem infinite_above (n : ℕ) : leM (standard n) infinite := by
  apply (leM_seq _ _).mpr
  exact (eventually_above n).mono fun _ hn => Nat.le_of_lt hn

theorem genuine_nonstandard : ∃ x : M, ∀ n : ℕ,
    leM (elementary n) x ∧ x ≠ elementary n :=
  ⟨infinite,fun n => ⟨infinite_above n,infinite_not_standard n⟩⟩

/-- Operations of the actual quotient language, not separately stipulated maps. -/
def addM (a b : M) : M := funMap (L := L) ArithFun.add ![a,b]
def mulM (a b : M) : M := funMap (L := L) ArithFun.mul ![a,b]

theorem addM_seq (f g : ℕ → ℕ) :
    addM (ofSeq f) (ofSeq g) = ofSeq (fun i => f i + g i) := by
  change (funMap (L := L) ArithFun.add (fun j : Fin 2 =>
    ((![f,g] j : ℕ → ℕ) : (U : Filter ℕ).Product (fun _ : ℕ => ℕ)))) = _
  exact FirstOrder.Language.Ultraproduct.funMap_cast (L := L) ArithFun.add ![f,g]

theorem mulM_seq (f g : ℕ → ℕ) :
    mulM (ofSeq f) (ofSeq g) = ofSeq (fun i => f i * g i) := by
  change (funMap (L := L) ArithFun.mul (fun j : Fin 2 =>
    ((![f,g] j : ℕ → ℕ) : (U : Filter ℕ).Product (fun _ : ℕ => ℕ)))) = _
  exact FirstOrder.Language.Ultraproduct.funMap_cast (L := L) ArithFun.mul ![f,g]

theorem exists_seq (x : M) : ∃ f : ℕ → ℕ, ofSeq f = x := by
  exact Quotient.exists_rep x

/-- Initial arithmetic cut of polynomial values in the positive base B=[i+2]. -/
def Poly (x : M) : Prop :=
  ∃ k : ℕ, leM x (ofSeq (fun i => (i+2)^k))

theorem std_poly (n : ℕ) : Poly (standard n) := by
  refine ⟨1, (leM_seq _ _).mpr ?_⟩
  exact (eventually_above n).mono fun i hi => by simp; omega

theorem infinite_poly : Poly infinite := by
  refine ⟨1, (leM_seq _ _).mpr ?_⟩
  apply Filter.Eventually.of_forall
  intro i
  simp [id]

theorem poly_initial {a b : M} (hb : Poly b) (hab : leM a b) : Poly a := by
  obtain ⟨f,rfl⟩ := exists_seq a
  obtain ⟨g,rfl⟩ := exists_seq b
  obtain ⟨k,hk⟩ := hb
  refine ⟨k, (leM_seq _ _).mpr ?_⟩
  exact ((leM_seq _ _).mp hab).and ((leM_seq _ _).mp hk) |>.mono
    (fun _ h => h.1.trans h.2)

theorem poly_add {a b : M} (ha : Poly a) (hb : Poly b) : Poly (addM a b) := by
  obtain ⟨f,rfl⟩ := exists_seq a
  obtain ⟨g,rfl⟩ := exists_seq b
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  rw [addM_seq]
  refine ⟨max r s + 1, (leM_seq _ _).mpr ?_⟩
  apply (((leM_seq _ _).mp hr).and ((leM_seq _ _).mp hs)).mono
  intro i h
  have hr' : (i+2)^r ≤ (i+2)^(max r s) := Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..)
  have hs' : (i+2)^s ≤ (i+2)^(max r s) := Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..)
  rw [pow_succ]
  calc
    f i + g i ≤ (i+2)^(max r s) + (i+2)^(max r s) := Nat.add_le_add (h.1.trans hr') (h.2.trans hs')
    _ = (i+2)^(max r s) * 2 := by omega
    _ ≤ (i+2)^(max r s) * (i+2) := Nat.mul_le_mul_left _ (by omega)

theorem poly_mul {a b : M} (ha : Poly a) (hb : Poly b) : Poly (mulM a b) := by
  obtain ⟨f,rfl⟩ := exists_seq a
  obtain ⟨g,rfl⟩ := exists_seq b
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  rw [mulM_seq]
  refine ⟨r+s, (leM_seq _ _).mpr ?_⟩
  apply (((leM_seq _ _).mp hr).and ((leM_seq _ _).mp hs)).mono
  intro i h
  rw [pow_add]
  exact Nat.mul_le_mul h.1 h.2

/-- An explicit omitted element: B raised to the varying exponent i+2. -/
def enormous : M := ofSeq (fun i => (i+2)^(i+2))

theorem enormous_not_poly : ¬ Poly enormous := by
  rintro ⟨k,hk⟩
  have hp := (leM_seq _ _).mp hk
  have hf : ∀ᶠ i in (U : Filter ℕ), False :=
    (hp.and (eventually_above k)).mono (fun i hi =>
      (not_lt_of_ge hi.1) (Nat.pow_lt_pow_right (by omega) (by omega)))
  exact Filter.eventually_const.mp hf

/-- A nonstandard proper polynomial initial arithmetic segment exists,
with genuine ambient order, standard numbers and the two basic operations. -/
theorem proper_polynomial_cut :
    (∀ n : ℕ, Poly (elementary n)) ∧ Poly infinite ∧
    ¬ Poly enormous ∧
    (∀ a b, Poly b → leM a b → Poly a) ∧
    (∀ a b, Poly a → Poly b → Poly (addM a b) ∧ Poly (mulM a b)) :=
  ⟨std_poly,infinite_poly,enormous_not_poly,
   fun _ _ h h' => poly_initial h h',
   fun _ _ h h' => ⟨poly_add h h',poly_mul h h'⟩⟩

/-- A genuine Mathlib first-order substructure, not just an external cut predicate. -/
def P : L.Substructure M where
  carrier := {x | Poly x}
  fun_mem := by
    intro n f x hx
    change ArithFun n at f
    cases f with
    | zero =>
      have h : x = elementary ∘ (fun _ : Fin 0 => (0 : ℕ)) := by
        funext i
        exact Fin.elim0 i
      rw [h, ← elementary.map_fun ArithFun.zero]
      exact std_poly 0
    | one =>
      have h : x = elementary ∘ (fun _ : Fin 0 => (0 : ℕ)) := by
        funext i
        exact Fin.elim0 i
      rw [h, ← elementary.map_fun ArithFun.one]
      exact std_poly 1
    | add =>
      have he : x = ![x 0,x 1] := by
        funext i
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;> rfl
      rw [he]
      exact poly_add (hx 0) (hx 1)
    | mul =>
      have he : x = ![x 0,x 1] := by
        funext i
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;> rfl
      rw [he]
      exact poly_mul (hx 0) (hx 1)

/-- Every ambient element below an element of the cut has a preimage
under the actual first-order substructure embedding. -/
theorem P_initial (a : P) (y : M) (hy : leM y (P.subtype a)) :
    ∃ b : P, P.subtype b = y :=
  ⟨⟨y,poly_initial a.property hy⟩,rfl⟩

theorem P_proper : ∃ a : M, ∀ b : P, P.subtype b ≠ a := by
  refine ⟨enormous,?_⟩
  intro b h
  exact enormous_not_poly (h ▸ b.property)

#print axioms elementary
#print axioms realizes_true_sentence
#print axioms genuine_nonstandard
#print axioms proper_polynomial_cut
#print axioms P_initial
#print axioms P_proper

end
end ATG.NonstandardArithmetic
