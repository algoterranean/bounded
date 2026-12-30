import Std
namespace Transfer2807

-- Logical kernel of literal tag compiler (Z2803 supplies native CNF decoder).
def source {X F W : Type} (decode : F → Option X) (base : F → W → Prop)
    (dummy : W) (f : F) (z : W) : Prop :=
  match decode f with
  | none => base f z
  | some _ => z = dummy

def target {X F W : Type} (decode : F → Option X) (base : F → W → Prop)
    (R : X → W → Prop) (f : F) (z : W) : Prop :=
  match decode f with
  | none => base f z
  | some x => R x z

def transfer {F W : Type} (P Q : F → W → Prop) : Prop :=
  ∀ f z, P f z → ∃ y, Q f y

/-- No witness-size assumption: the full unbounded totality statement and
ordinary proof-transfer sentence are logically equivalent under exact tag roundtrip. -/
theorem transfer_iff_total {X F W : Type} (tag : X → F) (decode : F → Option X)
    (base : F → W → Prop) (dummy : W) (R : X → W → Prop)
    (roundtrip : ∀ x, decode (tag x) = some x) :
    transfer (source decode base dummy) (target decode base R) ↔ ∀ x, ∃ y, R x y := by
  constructor
  · intro h x
    obtain ⟨w, hw⟩ := h (tag x) dummy (by simp [source,roundtrip])
    exact ⟨w,by simpa [target,roundtrip] using hw⟩
  · intro h f z hz
    cases hd : decode f with
    | none => exact ⟨z,by simpa [source,target,hd] using hz⟩
    | some x =>
      obtain ⟨w,hw⟩ := h x
      exact ⟨w,by simpa [target,hd] using hw⟩

/-- A translator on actual tagged proofs computes a solution to R. -/
theorem extract_selector {X F W : Type} (tag : X → F) (decode : F → Option X)
    (base : F → W → Prop) (dummy : W) (R : X → W → Prop)
    (roundtrip : ∀ x, decode (tag x) = some x)
    (g : F → W → W) (ok : ∀ f z, source decode base dummy f z → target decode base R f (g f z)) :
    ∀ x, R x (g (tag x) dummy) := by
  intro x
  exact (by simpa [target,roundtrip] using ok (tag x) dummy (by simp [source,roundtrip]))

/-- Conversely a uniform selector translates proofs, leaves ordinary fallback unchanged. -/
def translate {X F W : Type} (decode : F → Option X) (g : X → W) (f : F) (z : W) : W :=
  match decode f with | none => z | some x => g x

theorem selector_translates {X F W : Type} (decode : F → Option X) (base : F → W → Prop)
    (dummy : W) (R : X → W → Prop) (g : X → W) (ok : ∀ x, R x (g x)) :
    ∀ f z, source decode base dummy f z → target decode base R f (translate decode g f z) := by
  intro f z hz
  cases hd : decode f with
  | none => simpa [source,target,translate,hd] using hz
  | some x => simpa [target,translate,hd] using ok x

/-- Switch on explicit index to embed reversed inclusion among proof systems
sharing the same size degree. R is an arbitrary total search relation. -/
def switched {I X W : Type} (A : I → Bool) (R : X → W → Prop) (dummy : W)
    (i : I) (x : X) (y : W) : Prop := if A i then R x y else y = dummy

def switchTranslate {I W : Type} (B : I → Bool) (dummy : W) (i : I) (y : W) : W :=
  if B i then y else dummy

theorem subset_translates {I X W : Type} (A B : I → Bool) (R : X → W → Prop) (dummy : W)
    (sub : ∀ i, B i = true → A i = true) :
    ∀ i x y, switched A R dummy i x y → switched B R dummy i x (switchTranslate B dummy i y) := by
  intro i x y hy
  cases hb : B i with
  | false => simp [switched,switchTranslate,hb]
  | true => simpa [switched,switchTranslate,hb,sub i hb] using hy

/-- A translator from easy index to hard index would uniformly solve R.
The mathematical proof then accounts for FP closure under fixed index and dummy. -/
theorem missing_index_selector {I X W : Type} (A B : I → Bool) (R : X → W → Prop)
    (dummy : W) (i : I) (ha : A i = false) (hb : B i = true)
    (g : I → X → W → W)
    (ok : ∀ j x y, switched A R dummy j x y → switched B R dummy j x (g j x y)) :
    ∀ x, R x (g i x dummy) := by
  intro x
  simpa [switched,hb] using ok i x dummy (by simp [switched,ha])

/-- All switched TFNP relations have witnesses with the same supplied bound;
this certifies length simulation rather than algorithmic simulation. -/
theorem switched_bound {I X W : Type} (A : I → Bool) (R : X → W → Prop) (dummy : W)
    (len : W → Nat) (b : X → Nat) (hb : ∀ x, len dummy ≤ b x)
    (small : ∀ x, ∃ w, R x w ∧ len w ≤ b x) :
    ∀ i x, ∃ w, switched A R dummy i x w ∧ len w ≤ b x := by
  intro i x
  cases ha : A i with
  | false => exact ⟨dummy,by simp [switched,ha],hb x⟩
  | true => obtain ⟨w,hw,hl⟩ := small x; exact ⟨w,by simpa [switched,ha] using hw,hl⟩

#print axioms transfer_iff_total
#print axioms extract_selector
#print axioms selector_translates
#print axioms subset_translates
#print axioms missing_index_selector
#print axioms switched_bound
end Transfer2807
