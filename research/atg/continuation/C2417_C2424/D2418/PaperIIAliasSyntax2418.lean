import PaperIIAliasNumerical2418
import BinaryPVFOL

/-! Relate alias language syntax to the actual binary first-order model
semantics, after the standard numerical interpretation has been checked. -/
namespace ATG.PaperII.RealizedOpen2418
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
noncomputable section

def aliasValue (L : AliasLanguage) (M : Structure) {n : Nat} :
    ATerm L n → Env M n → M.Carrier
  | .var i, x => x i
  | .app f ts, x =>
    M.func (L.representative f) (fun j => aliasValue L M (ts j) x)

theorem translate_value (L : AliasLanguage) (M : Structure) {n : Nat} :
    (t : ATerm L n) → (x : Env M n) →
      value M (translateTerm L t) x = aliasValue L M t x
  | .var _, _ => rfl
  | .app f ts, x => by
    change M.func (L.representative f) (fun j => value M (translateTerm L (ts j)) x) =
      M.func (L.representative f) (fun j => aliasValue L M (ts j) x)
    congr 1
    funext j
    exact translate_value L M (ts j) x

def aliasHolds (L : AliasLanguage) (M : Structure) {n : Nat} (x : Env M n) :
    AOpen L n → Prop
  | .falsum => False
  | .eq a b => aliasValue L M a x = aliasValue L M b x
  | .le a b => M.le (aliasValue L M a x) (aliasValue L M b x)
  | .not p => ¬ aliasHolds L M x p
  | .and p q => aliasHolds L M x p ∧ aliasHolds L M x q
  | .or p q => aliasHolds L M x p ∨ aliasHolds L M x q
  | .imp p q => aliasHolds L M x p → aliasHolds L M x q

theorem translate_holds_open (L : AliasLanguage) (M : Structure) {n : Nat}
    (p : AOpen L n) (x : Env M n) :
    Holds M x (embedOpen (translateOpen L p)) ↔ aliasHolds L M x p := by
  induction p <;> simp_all only [Holds,embedOpen,translateOpen,aliasHolds,translate_value]



#print axioms translate_value
#print axioms translate_holds_open

end
end ATG.PaperII.RealizedOpen2418
