import PaperIIAliasSyntax2418

/-! The exact extensional quotient of formed numerical functions, and
transport of all first-order statements into the historical PV syntax.
The existential characterization of all actual FP functions is kept
separate from any claim of a machine-to-code compiler. -/
namespace ATG.PaperII.SemanticNames2426
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.PaperII.RealizedOpen2418
noncomputable section

def Realized (n : Nat) (f : Args n → Nat) : Prop :=
  ∃ c : Code n, ∀ x, evalCode c x = f x

def Names (n : Nat) := {f : Args n → Nat // Realized n f}

def chosenCode {n : Nat} (f : Names n) : Code n :=
  Classical.choose f.property

theorem chosenCode_correct {n : Nat} (f : Names n) :
    ∀ x, evalCode (chosenCode f) x = f.val x :=
  Classical.choose_spec f.property

def allRealized : AliasLanguage where
  Symbol := Names
  numerical := fun f => f.val
  representative := chosenCode
  realized := chosenCode_correct

def nameOfCode {n : Nat} (c : Code n) : Names n :=
  ⟨evalCode c, c, fun _ => rfl⟩

theorem code_roundtrip_standard {n : Nat} (c : Code n) :
    ∀ x, evalCode (chosenCode (nameOfCode c)) x = evalCode c x :=
  chosenCode_correct (nameOfCode c)

theorem name_roundtrip {n : Nat} (f : Names n) :
    nameOfCode (chosenCode f) = f := by
  apply Subtype.ext
  exact funext (chosenCode_correct f)

theorem name_eq_iff {n : Nat} (c d : Code n) :
    nameOfCode c = nameOfCode d ↔ ∀ x, evalCode c x = evalCode d x := by
  constructor
  · intro h x
    exact congrArg (fun f : Names n => f.val x) h
  · intro h
    apply Subtype.ext
    exact funext h

/-- Any particular symbol vocabulary having independently established
formed representations can be realized in the all-formed names language.
This does not claim that a polynomial-output bound supplies a code. -/
def mapName (L : AliasLanguage) {n : Nat} (f : L.Symbol n) : Names n :=
  ⟨L.numerical f, L.representative f, L.realized f⟩

/-- All first-order connectives and unbounded quantifiers are retained
in the translation; this is not just open-matrix equivalence. -/
inductive AForm (L : AliasLanguage) : Nat → Type
  | falsum {n : Nat} : AForm L n
  | eq {n : Nat} : ATerm L n → ATerm L n → AForm L n
  | le {n : Nat} : ATerm L n → ATerm L n → AForm L n
  | imp {n : Nat} : AForm L n → AForm L n → AForm L n
  | and {n : Nat} : AForm L n → AForm L n → AForm L n
  | or {n : Nat} : AForm L n → AForm L n → AForm L n
  | not {n : Nat} : AForm L n → AForm L n
  | all {n : Nat} : AForm L (n+1) → AForm L n
  | some {n : Nat} : AForm L (n+1) → AForm L n

def translateForm (L : AliasLanguage) : {n : Nat} → AForm L n → Form n
  | _, .falsum => .falsum
  | _, .eq a b => .eq (translateTerm L a) (translateTerm L b)
  | _, .le a b => .le (translateTerm L a) (translateTerm L b)
  | _, .imp p q => .imp (translateForm L p) (translateForm L q)
  | _, .and p q => .and (translateForm L p) (translateForm L q)
  | _, .or p q => .or (translateForm L p) (translateForm L q)
  | _, .not p => .not (translateForm L p)
  | _, .all p => .all (translateForm L p)
  | _, .some p => .some (translateForm L p)

def aliasHoldsForm (L : AliasLanguage) (M : Structure) :
    {n : Nat} → Env M n → AForm L n → Prop
  | _, _, .falsum => False
  | _, x, .eq a b => aliasValue L M a x = aliasValue L M b x
  | _, x, .le a b => M.le (aliasValue L M a x) (aliasValue L M b x)
  | _, x, .imp p q => aliasHoldsForm L M x p → aliasHoldsForm L M x q
  | _, x, .and p q => aliasHoldsForm L M x p ∧ aliasHoldsForm L M x q
  | _, x, .or p q => aliasHoldsForm L M x p ∨ aliasHoldsForm L M x q
  | _, x, .not p => ¬ aliasHoldsForm L M x p
  | _, x, .all p => ∀ y : M.Carrier, aliasHoldsForm L M (extend y x) p
  | _, x, .some p => ∃ y : M.Carrier, aliasHoldsForm L M (extend y x) p

theorem translate_holds_form (L : AliasLanguage) (M : Structure) {n : Nat}
    (p : AForm L n) :
    ∀ x : Env M n, Holds M x (translateForm L p) ↔ aliasHoldsForm L M x p := by
  induction p <;> intro x <;>
    simp_all only [Holds,translateForm,aliasHoldsForm,translate_value]

/-- Actual model condition sufficing for extensional interpretation
of every semantically realized function, independent of syntactic choice. -/
def TrueOpenModel (M : Structure) : Prop :=
  ∀ {n : Nat} (p : OpenFormula n), (∀ x, standardEval x p) →
    ∀ y : Env M n, Holds M y (embedOpen p)

theorem codes_extensional (M : Structure) (hM : TrueOpenModel M)
    {n : Nat} (c d : Code n) (h : ∀ x, evalCode c x = evalCode d x)
    (y : Env M n) : M.func c y = M.func d y := by
  let t : Term n := .app c Term.var
  let u : Term n := .app d Term.var
  have hs : ∀ x, standardEval x (.eq t u) := by
    intro x
    change evalCode c (fun j => x j) = evalCode d (fun j => x j)
    exact h x
  have hm := hM (.eq t u) hs y
  change M.func c (fun j => y j) = M.func d (fun j => y j) at hm
  exact hm

theorem chosen_code_independent (M : Structure) (hM : TrueOpenModel M)
    {n : Nat} (c : Code n) (y : Env M n) :
    M.func (chosenCode (nameOfCode c)) y = M.func c y :=
  codes_extensional M hM _ _ (code_roundtrip_standard c) y

#print axioms chosenCode_correct
#print axioms code_roundtrip_standard
#print axioms name_roundtrip
#print axioms name_eq_iff
#print axioms translate_holds_form
#print axioms codes_extensional
#print axioms chosen_code_independent
end
end ATG.PaperII.SemanticNames2426
