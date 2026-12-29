import PaperIISemanticNames2426
import BinaryPVProof

/-! Formula transport commutes with actual first-order substitution
including bound-variable lifting. Thus the semantic name extension
does not change the interpretation of logical derivation rules. -/
namespace ATG.PaperII.AliasSubstitution2426
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.PaperII.RealizedOpen2418 ATG.PaperII.SemanticNames2426
noncomputable section

def mixed (L : AliasLanguage) : AliasLanguage where
  Symbol := fun n => Code n ⊕ L.Symbol n
  numerical := fun f => f.elim evalCode L.numerical
  representative := fun f => f.elim id L.representative
  realized := fun f x => by
    cases f with
    | inl c => rfl
    | inr s => exact L.realized s x

def embedOldTerm (L : AliasLanguage) {n : Nat} : Term n → ATerm (mixed L) n
  | .var i => .var i
  | .app c ts => .app (.inl c) (fun j => embedOldTerm L (ts j))

theorem embedOldTerm_translate (L : AliasLanguage) {n : Nat} :
    ∀ t : Term n, translateTerm (mixed L) (embedOldTerm L t) = t
  | .var i => rfl
  | .app c ts => by
    change Term.app c (fun j => translateTerm (mixed L) (embedOldTerm L (ts j))) = .app c ts
    congr 1
    funext j
    exact embedOldTerm_translate L (ts j)

def embedOldForm (L : AliasLanguage) : {n : Nat} → Form n → AForm (mixed L) n
  | _, .falsum => .falsum
  | _, .eq a b => .eq (embedOldTerm L a) (embedOldTerm L b)
  | _, .le a b => .le (embedOldTerm L a) (embedOldTerm L b)
  | _, .imp p q => .imp (embedOldForm L p) (embedOldForm L q)
  | _, .and p q => .and (embedOldForm L p) (embedOldForm L q)
  | _, .or p q => .or (embedOldForm L p) (embedOldForm L q)
  | _, .not p => .not (embedOldForm L p)
  | _, .all p => .all (embedOldForm L p)
  | _, .some p => .some (embedOldForm L p)

theorem embedOldForm_translate (L : AliasLanguage) {n : Nat} (p : Form n) :
    translateForm (mixed L) (embedOldForm L p) = p := by
  induction p <;> simp_all only [translateForm,embedOldForm,embedOldTerm_translate]

abbrev ASub (L : AliasLanguage) (n m : Nat) := Fin n → ATerm L m

def aRenameTerm (L : AliasLanguage) {n m : Nat} (r : Fin n → Fin m) :
    ATerm L n → ATerm L m
  | .var i => .var (r i)
  | .app f ts => .app f (fun j => aRenameTerm L r (ts j))

theorem rename_translate (L : AliasLanguage) {n m : Nat} (r : Fin n → Fin m) :
    ∀ t : ATerm L n,
      translateTerm L (aRenameTerm L r t) = renameTerm r (translateTerm L t)
  | .var i => rfl
  | .app f ts => by
    change Term.app (L.representative f) _ = Term.app (L.representative f) _
    congr 1
    funext j
    exact rename_translate L r (ts j)

def aSubstTerm (L : AliasLanguage) {n m : Nat} (s : ASub L n m) :
    ATerm L n → ATerm L m
  | .var i => s i
  | .app f ts => .app f (fun j => aSubstTerm L s (ts j))

def translateSub (L : AliasLanguage) {n m : Nat} (s : ASub L n m) : Sub n m :=
  fun i => translateTerm L (s i)

theorem substTerm_translate (L : AliasLanguage) {n m : Nat} (s : ASub L n m) :
    ∀ t : ATerm L n,
      translateTerm L (aSubstTerm L s t) = substTerm (translateSub L s) (translateTerm L t)
  | .var i => rfl
  | .app f ts => by
    change Term.app (L.representative f) _ = Term.app (L.representative f) _
    congr 1
    funext j
    exact substTerm_translate L s (ts j)

def aLiftSub (L : AliasLanguage) {n m : Nat} (s : ASub L n m) : ASub L (n+1) (m+1) :=
  Fin.cases (.var 0) (fun j => aRenameTerm L Fin.succ (s j))

theorem liftSub_translate (L : AliasLanguage) {n m : Nat} (s : ASub L n m) :
    translateSub L (aLiftSub L s) = liftSub (translateSub L s) := by
  funext j
  cases j using Fin.cases
  · rfl
  · exact rename_translate L Fin.succ (s _)

def aSubst (L : AliasLanguage) {n : Nat} (p : AForm L n) :
    {m : Nat} → ASub L n m → AForm L m
  | _, s => match p with
    | .falsum => .falsum
    | .eq a b => .eq (aSubstTerm L s a) (aSubstTerm L s b)
    | .le a b => .le (aSubstTerm L s a) (aSubstTerm L s b)
    | .imp q r => .imp (aSubst L q s) (aSubst L r s)
    | .and q r => .and (aSubst L q s) (aSubst L r s)
    | .or q r => .or (aSubst L q s) (aSubst L r s)
    | .not q => .not (aSubst L q s)
    | .all q => .all (aSubst L q (aLiftSub L s))
    | .some q => .some (aSubst L q (aLiftSub L s))

theorem subst_translate (L : AliasLanguage) {n : Nat} (p : AForm L n) :
    ∀ {m : Nat} (s : ASub L n m),
      translateForm L (aSubst L p s) = subst (translateSub L s) (translateForm L p) := by
  induction p <;> intro m s <;>
    simp_all only [aSubst,translateForm,subst,substTerm_translate,liftSub_translate]

def aUp (L : AliasLanguage) {n : Nat} (p : AForm L n) : AForm L (n+1) :=
  aSubst L p fun j => .var j.succ

def aInstance (L : AliasLanguage) {n : Nat} (p : AForm L (n+1)) (t : ATerm L n) : AForm L n :=
  aSubst L p (Fin.cases t ATerm.var)

theorem up_translate (L : AliasLanguage) {n : Nat} (p : AForm L n) :
    translateForm L (aUp L p) = up (translateForm L p) := by
  unfold aUp up
  rw [subst_translate]
  rfl

theorem instance_translate (L : AliasLanguage) {n : Nat} (p : AForm L (n+1)) (t : ATerm L n) :
    translateForm L (aInstance L p t) = instanceOf (translateForm L p) (translateTerm L t) := by
  unfold aInstance instanceOf
  rw [subst_translate]
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

#print axioms embedOldTerm_translate
#print axioms embedOldForm_translate
#print axioms rename_translate
#print axioms substTerm_translate
#print axioms liftSub_translate
#print axioms subst_translate
#print axioms up_translate
#print axioms instance_translate
end
end ATG.PaperII.AliasSubstitution2426
