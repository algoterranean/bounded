import AllAlias3014
import BinaryPVBoundedInduction
namespace A3022
open A3014
open ATG.PaperII.RealizedOpen2418
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
noncomputable section

inductive ABounded (L:AliasLanguage):Nat→Type
  | openF {n}:AOpen L n→ABounded L n
  | not {n}:ABounded L n→ABounded L n
  | and {n}:ABounded L n→ABounded L n→ABounded L n
  | or {n}:ABounded L n→ABounded L n→ABounded L n
  | imp {n}:ABounded L n→ABounded L n→ABounded L n
  | someLE {n}:ATerm L n→ABounded L (n+1)→ABounded L n
  | allLE {n}:ATerm L n→ABounded L (n+1)→ABounded L n

def boundedTranslate (L:AliasLanguage):{n:Nat}→ABounded L n→BForm n
  | _,.openF p=>.openF (translateOpen L p)
  | _,.not p=>.not (boundedTranslate L p)
  | _,.and p q=>.and (boundedTranslate L p) (boundedTranslate L q)
  | _,.or p q=>.or (boundedTranslate L p) (boundedTranslate L q)
  | _,.imp p q=>.imp (boundedTranslate L p) (boundedTranslate L q)
  | _,.someLE t p=>.someLE (translateTerm L t) (boundedTranslate L p)
  | _,.allLE t p=>.allLE (translateTerm L t) (boundedTranslate L p)

def boundedAliasHolds (L:AliasLanguage)(M:Structure):{n:Nat}→(p:ABounded L n)→Env M n→Prop
  | _,.openF p,x=>aliasHolds L M x p
  | _,.not p,x=>¬boundedAliasHolds L M p x
  | _,.and p q,x=>boundedAliasHolds L M p x ∧ boundedAliasHolds L M q x
  | _,.or p q,x=>boundedAliasHolds L M p x ∨ boundedAliasHolds L M q x
  | _,.imp p q,x=>boundedAliasHolds L M p x → boundedAliasHolds L M q x
  | _,.someLE t p,x=>∃ y:M.Carrier,M.le y (aliasValue L M t x)∧boundedAliasHolds L M p (extend y x)
  | _,.allLE t p,x=>∀ y:M.Carrier,M.le y (aliasValue L M t x)→boundedAliasHolds L M p (extend y x)

theorem bounded_translate_holds (L:AliasLanguage)(M:Structure):{n:Nat}→(p:ABounded L n)→(x:Env M n)→
    Holds M x (bEmbed (boundedTranslate L p)) ↔ boundedAliasHolds L M p x
  | _,.openF p,x=>translate_holds_open L M p x
  | _,.not p,x=>by simp only [boundedTranslate,bEmbed,Holds,boundedAliasHolds,bounded_translate_holds L M p x]
  | _,.and p q,x=>by simp only [boundedTranslate,bEmbed,Holds,boundedAliasHolds,bounded_translate_holds L M p x,bounded_translate_holds L M q x]
  | _,.or p q,x=>by simp only [boundedTranslate,bEmbed,Holds,boundedAliasHolds,bounded_translate_holds L M p x,bounded_translate_holds L M q x]
  | _,.imp p q,x=>by simp only [boundedTranslate,bEmbed,Holds,boundedAliasHolds,bounded_translate_holds L M p x,bounded_translate_holds L M q x]
  | _,.someLE t p,x=>by
    rw [boundedTranslate,some_sem,translate_value]
    simp only [boundedAliasHolds,bounded_translate_holds L M p]
  | _,.allLE t p,x=>by
    rw [boundedTranslate,all_sem,translate_value]
    simp only [boundedAliasHolds,bounded_translate_holds L M p]

def FullBounded (M:Structure):Prop :=
  ∀ {n:Nat}(p:ABounded allCobham n),
    (∀ x,boundedAliasHolds allCobham standardStructure p x)→
      ∀ x:Env M n,boundedAliasHolds allCobham M p x

theorem all_alias_bounded (M:Structure)
    (h:∀ {n:Nat}(p:BForm n),(∀ x,Holds standardStructure x (bEmbed p))→∀ x:Env M n,Holds M x (bEmbed p)):
    FullBounded M:=by
  intro n p hp x
  apply (bounded_translate_holds allCobham M p x).mp
  exact h _ (fun y=>(bounded_translate_holds allCobham standardStructure p y).mpr (hp y)) x

#print axioms bounded_translate_holds
#print axioms all_alias_bounded
end
end A3022
