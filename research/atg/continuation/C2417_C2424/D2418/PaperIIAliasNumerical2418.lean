import BinaryPVOpenInduction

/-! Syntactic and standard-semantic translation of ordinary numerical
symbols carrying an explicit intrinsic formed-code realization.  This
uses the historical formed Code, Term and OpenFormula, not a replacement
arithmetic grammar.  Cobham completeness for arbitrary FP functions is
a separate mathematical equivalence, NOT a theorem of this file. -/
namespace ATG.PaperII.RealizedOpen2418
open ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
noncomputable section

structure AliasLanguage where
  Symbol : Nat → Type
  numerical : {n : Nat} → Symbol n → Args n → Nat
  representative : {n : Nat} → Symbol n → Code n
  realized : ∀ {n : Nat} (s : Symbol n) (x : Args n),
    evalCode (representative s) x = numerical s x

inductive ATerm (L : AliasLanguage) (m : Nat) : Type
  | var : Fin m → ATerm L m
  | app {n : Nat} : L.Symbol n → (Fin n → ATerm L m) → ATerm L m

def translateTerm (L : AliasLanguage) {n : Nat} : ATerm L n → Term n
  | .var i => .var i
  | .app f ts => .app (L.representative f) (fun j => translateTerm L (ts j))

def aliasNumerical (L : AliasLanguage) {n : Nat} : ATerm L n → Args n → Nat
  | .var i, x => x i
  | .app f ts, x => L.numerical f (fun j => aliasNumerical L (ts j) x)

theorem translate_numerical (L : AliasLanguage) {n : Nat} :
    (t : ATerm L n) → (x : Args n) →
      evalTerm (translateTerm L t) x = aliasNumerical L t x
  | .var _, _ => rfl
  | .app f ts, x => by
    change evalCode (L.representative f) (fun j => evalTerm (translateTerm L (ts j)) x) =
      L.numerical f (fun j => aliasNumerical L (ts j) x)
    rw [show (fun j => evalTerm (translateTerm L (ts j)) x) =
      (fun j => aliasNumerical L (ts j) x) from
      funext (fun j => translate_numerical L (ts j) x)]
    exact L.realized f _

inductive AOpen (L : AliasLanguage) (n : Nat) where
  | falsum
  | eq (a b : ATerm L n)
  | le (a b : ATerm L n)
  | not (p : AOpen L n)
  | and (p q : AOpen L n)
  | or (p q : AOpen L n)
  | imp (p q : AOpen L n)

def translateOpen (L : AliasLanguage) {n : Nat} : AOpen L n → OpenFormula n
  | .falsum => .falsum
  | .eq a b => .eq (translateTerm L a) (translateTerm L b)
  | .le a b => .le (translateTerm L a) (translateTerm L b)
  | .not p => .not (translateOpen L p)
  | .and p q => .and (translateOpen L p) (translateOpen L q)
  | .or p q => .or (translateOpen L p) (translateOpen L q)
  | .imp p q => .imp (translateOpen L p) (translateOpen L q)

def aliasStandard (L : AliasLanguage) {n : Nat} (x : Args n) : AOpen L n → Prop
  | .falsum => False
  | .eq a b => aliasNumerical L a x = aliasNumerical L b x
  | .le a b => aliasNumerical L a x ≤ aliasNumerical L b x
  | .not p => ¬ aliasStandard L x p
  | .and p q => aliasStandard L x p ∧ aliasStandard L x q
  | .or p q => aliasStandard L x p ∨ aliasStandard L x q
  | .imp p q => aliasStandard L x p → aliasStandard L x q

theorem translate_standard_open (L : AliasLanguage) {n : Nat}
    (p : AOpen L n) (x : Args n) :
    standardEval x (translateOpen L p) ↔ aliasStandard L x p := by
  induction p <;> simp_all only [standardEval,translateOpen,aliasStandard,translate_numerical]


#print axioms translate_numerical
#print axioms translate_standard_open

end
end ATG.PaperII.RealizedOpen2418
