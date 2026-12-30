import Std
namespace L2046

def passes {A : Type} (V : A → Bool) (chosen : Option A) (w : A) : Prop :=
  match chosen with
  | some a => V a = true
  | none => V w = false

def pick {A : Type} (V : A → Bool) (first : A) (extra : Option A) : Option A :=
  if V first then some first
  else match extra with
    | some a => if V a then some a else none
    | none => none

theorem firstPasses {A : Type} (V : A → Bool) (a : A) (b : Option A) :
    passes V (pick V a b) a := by
  cases b with
  | none => cases ha : V a <;> simp [pick, passes, ha]
  | some b => cases ha : V a <;> cases hb : V b <;> simp [pick, passes, ha, hb]

theorem noPickFirstInvalid {A : Type} (V : A → Bool) (a : A) (b : Option A)
    (h : pick V a b = none) : V a = false := by
  cases ha : V a <;> simp_all [pick]

theorem noPickExtraInvalid {A : Type} (V : A → Bool) (a b : A)
    (h : pick V a (some b) = none) : V b = false := by
  cases ha : V a <;> cases hb : V b <;> simp_all [pick]

theorem failureUpgrade {A : Type} (V : A → Bool) (a b : A) (extra : Option A)
    (hf : ¬ passes V (pick V a extra) b) : V a = false ∧ V b = true ∧ pick V a extra = none := by
  cases extra with
  | none => cases ha : V a <;> cases hb : V b <;> simp_all [pick, passes]
  | some c => cases ha : V a <;> cases hb : V b <;> cases hc : V c <;> simp_all [pick, passes]

theorem stableChosen {A : Type} (V : A → Bool) (a b : A) (ex : Option A)
    (h : pick V a ex = some b) (hb : V b = true) (w : A) :
    passes V (pick V a ex) w := by simp [h, passes, hb]

#print axioms firstPasses
#print axioms noPickFirstInvalid
#print axioms noPickExtraInvalid
#print axioms failureUpgrade
#print axioms stableChosen
end L2046
