import LiteralFOLTranslate

namespace ATG.LiteralFOL
open ATG.TwoSorted ATG.TwoSorted.FullFormula FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped FirstOrder
noncomputable section

abbrev Carrier (M : Model.{0,0}) := M.Num⊕M.Str

def readNum (M : Model.{0,0}) : Carrier M→M.Num
  | .inl a=>a
  | .inr _=>M.zero

def sumFun (M : Model.{0,0}) : ∀ {k},Func k→(Fin k→Carrier M)→Carrier M
  | _,.zero,_=>.inl M.zero
  | _,.one,_=>.inl M.one
  | _,.add,x=>.inl (M.add (readNum M (x 0)) (readNum M (x 1)))
  | _,.mul,x=>.inl (M.mul (readNum M (x 0)) (readNum M (x 1)))
  | _,.len,x=>match x 0 with
    | .inl _=>.inl M.zero
    | .inr a=>.inl (M.length a)

def sumRel (M : Model.{0,0}) : ∀ {k},Rel k→(Fin k→Carrier M)→Prop
  | _,.num,x=>match x 0 with | .inl _=>True | .inr _=>False
  | _,.str,x=>match x 0 with | .inl _=>False | .inr _=>True
  | _,.le,x=>match x 0,x 1 with | .inl a,.inl b=>M.le a b | _,_=>False
  | _,.bit,x=>match x 0,x 1 with | .inl a,.inr b=>M.bit a b | _,_=>False

def sumStructure (M : Model.{0,0}) : lang.Structure (Carrier M) where
  funMap := fun f x=>sumFun M f x
  RelMap := fun r x=>sumRel M r x

def sumInterp (M : Model.{0,0}) : letI := sumStructure M; SortedInterp M (Carrier M) := by
  letI := sumStructure M
  refine {
  num := Sum.inl
  str := Sum.inr
  num_inj := Sum.inl_injective
  str_inj := Sum.inr_injective
  num_range := by
    intro v
    cases v with
    | inl a =>
      change True↔∃ b,Sum.inl b=Sum.inl a
      simp
    | inr a =>
      change False↔∃ b,Sum.inl b=Sum.inr a
      simp
  str_range := by
    intro v
    cases v with
    | inl a =>
      change False↔∃ b,Sum.inr b=Sum.inl a
      simp
    | inr a =>
      change True↔∃ b,Sum.inr b=Sum.inr a
      simp
  zero_val := rfl
  one_val := rfl
  add_val _ _ := rfl
  mul_val _ _ := rfl
  len_val _ := rfl
  le_val _ _ := Iff.rfl
  bit_val _ _ := Iff.rfl }

variable (V : Type) [lang.Structure V]

def isNum (v : V) : Prop := RelMap (L:=lang) Rel.num ![v]
def isStr (v : V) : Prop := RelMap (L:=lang) Rel.str ![v]

/-- The exact sort conditions needed for the two-sorted interpretation.
    No partition assumption is needed: guard quantifiers range over
    the specified predicates, including if ambient elements overlap. -/
structure TagClosed : Prop where
  numExists : ∃ v : V,isNum V v
  strExists : ∃ v : V,isStr V v
  zero_num : isNum V (funMap (L:=lang) Func.zero Fin.elim0)
  one_num : isNum V (funMap (L:=lang) Func.one Fin.elim0)
  add_num : ∀ a b : V,isNum V a→isNum V b→isNum V (funMap (L:=lang) Func.add ![a,b])
  mul_num : ∀ a b : V,isNum V a→isNum V b→isNum V (funMap (L:=lang) Func.mul ![a,b])
  len_num : ∀ a : V,isStr V a→isNum V (funMap (L:=lang) Func.len ![a])

def modelOfFO (C : TagClosed V) : Model.{0,0} where
  Num := {v : V // isNum V v}
  Str := {v : V // isStr V v}
  zero := ⟨_,C.zero_num⟩
  one := ⟨_,C.one_num⟩
  add a b := ⟨_,C.add_num a.val b.val a.property b.property⟩
  mul a b := ⟨_,C.mul_num a.val b.val a.property b.property⟩
  length a := ⟨_,C.len_num a.val a.property⟩
  le a b := RelMap (L:=lang) Rel.le ![a.val,b.val]
  bit a b := RelMap (L:=lang) Rel.bit ![a.val,b.val]

def interpOfFO (C : TagClosed V) : SortedInterp (modelOfFO V C) V where
  num := Subtype.val
  str := Subtype.val
  num_inj := Subtype.val_injective
  str_inj := Subtype.val_injective
  num_range := fun v=>⟨fun h=>⟨⟨v,h⟩,rfl⟩,fun ⟨a,ha⟩=>ha ▸ a.property⟩
  str_range := fun v=>⟨fun h=>⟨⟨v,h⟩,rfl⟩,fun ⟨a,ha⟩=>ha ▸ a.property⟩
  zero_val := rfl
  one_val := rfl
  add_val _ _ := rfl
  mul_val _ _ := rfl
  len_val _ := rfl
  le_val _ _ := Iff.rfl
  bit_val _ _ := Iff.rfl

theorem sum_tagClosed (M : Model.{0,0}) (a : M.Str) :
    letI := sumStructure M; TagClosed (Carrier M) := by
  letI := sumStructure M
  refine {
  numExists := ⟨Sum.inl M.zero,trivial⟩
  strExists := ⟨Sum.inr a,trivial⟩
  zero_num := trivial
  one_num := trivial
  add_num _ _ _ _ := trivial
  mul_num _ _ _ _ := trivial
  len_num v h := by
    cases v with
    | inl a=>exact False.elim h
    | inr a=>trivial }

end
end ATG.LiteralFOL
