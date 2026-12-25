import LiteralFOLFormulaRealize
import LiteralFOLSortedModels
import Mathlib.ModelTheory.Satisfiability

namespace ATG.LiteralFOL
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped FirstOrder
noncomputable section

def tagNumEx : lang.Sentence := (relOne Rel.num lastTerm).ex
def tagStrEx : lang.Sentence := (relOne Rel.str lastTerm).ex
def tagZero : lang.Sentence := relOne Rel.num (constTerm Func.zero)
def tagOne : lang.Sentence := relOne Rel.num (constTerm Func.one)

def bvar (n : Nat) (i : Fin n) : MT Empty n := .var (.inr i)

def tagAdd : lang.Sentence :=
  .all (.all ((relOne Rel.num (bvar 2 0) ⊓ relOne Rel.num (bvar 2 1)).imp
    (relOne Rel.num (addTerm (bvar 2 0) (bvar 2 1)))))
def tagMul : lang.Sentence :=
  .all (.all ((relOne Rel.num (bvar 2 0) ⊓ relOne Rel.num (bvar 2 1)).imp
    (relOne Rel.num (mulTerm (bvar 2 0) (bvar 2 1)))))
def tagLen : lang.Sentence :=
  .all ((relOne Rel.str (bvar 1 0)).imp (relOne Rel.num (lenTerm (bvar 1 0))))

def tagAxioms : lang.Theory :=
  {φ | φ∈[tagNumEx,tagStrEx,tagZero,tagOne,tagAdd,tagMul,tagLen]}

variable (V : Type) [lang.Structure V]

theorem tagNumEx_realize : V ⊨ tagNumEx ↔ ∃ a : V,isNum V a := by
  unfold tagNumEx Sentence.Realize Formula.Realize
  simp [BoundedFormula.realize_ex,relOne_realize,lastTerm_realize,isNum]
theorem tagStrEx_realize : V ⊨ tagStrEx ↔ ∃ a : V,isStr V a := by
  unfold tagStrEx Sentence.Realize Formula.Realize
  simp [BoundedFormula.realize_ex,relOne_realize,lastTerm_realize,isStr]
theorem tagZero_realize : V ⊨ tagZero ↔ isNum V (funMap (L:=lang) Func.zero Fin.elim0) := by
  unfold tagZero Sentence.Realize Formula.Realize
  rw [relOne_realize]
  have he : (fun i : Fin 0=>((Fin.elim0 i : MT Empty 0).realize (Sum.elim (default : Empty→V) (default : Fin 0→V))))=Fin.elim0 := by
    funext i; exact Fin.elim0 i
  simp only [constTerm,Term.realize_func,he,isNum]
theorem tagOne_realize : V ⊨ tagOne ↔ isNum V (funMap (L:=lang) Func.one Fin.elim0) := by
  unfold tagOne Sentence.Realize Formula.Realize
  rw [relOne_realize]
  have he : (fun i : Fin 0=>((Fin.elim0 i : MT Empty 0).realize (Sum.elim (default : Empty→V) (default : Fin 0→V))))=Fin.elim0 := by
    funext i; exact Fin.elim0 i
  simp only [constTerm,Term.realize_func,he,isNum]

theorem bvar_two_first (a b : V) :
    (bvar 2 0).realize (Sum.elim (default : Empty→V) (Fin.snoc (Fin.snoc (default : Fin 0→V) a) b))=a := by rfl
theorem bvar_two_last (a b : V) :
    (bvar 2 1).realize (Sum.elim (default : Empty→V) (Fin.snoc (Fin.snoc (default : Fin 0→V) a) b))=b := by rfl
theorem bvar_one (a : V) :
    (bvar 1 0).realize (Sum.elim (default : Empty→V) (Fin.snoc (default : Fin 0→V) a))=a := by rfl

theorem tagAdd_realize : V ⊨ tagAdd ↔ ∀ a b : V,isNum V a→isNum V b→isNum V (funMap (L:=lang) Func.add ![a,b]) := by
  unfold tagAdd Sentence.Realize Formula.Realize
  simp only [BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    relOne_realize,addTerm,Term.realize_func,term_vec_two,bvar_two_first,bvar_two_last,isNum]
  exact forall_congr' (fun _=>forall_congr' (fun _=>and_imp))
theorem tagMul_realize : V ⊨ tagMul ↔ ∀ a b : V,isNum V a→isNum V b→isNum V (funMap (L:=lang) Func.mul ![a,b]) := by
  unfold tagMul Sentence.Realize Formula.Realize
  simp only [BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    relOne_realize,mulTerm,Term.realize_func,term_vec_two,bvar_two_first,bvar_two_last,isNum]
  exact forall_congr' (fun _=>forall_congr' (fun _=>and_imp))
theorem tagLen_realize : V ⊨ tagLen ↔ ∀ a : V,isStr V a→isNum V (funMap (L:=lang) Func.len ![a]) := by
  unfold tagLen Sentence.Realize Formula.Realize
  simp only [BoundedFormula.realize_all,BoundedFormula.realize_imp,relOne_realize,lenTerm,
    Term.realize_func,term_vec_one,bvar_one,isStr,isNum]

/-- The seven explicit sortedness sentences characterize exactly the
    interpretation conditions, with no postulated sort semantics. -/
theorem tagAxioms_models_iff : (∀ φ∈tagAxioms,V ⊨ φ) ↔ TagClosed V := by
  constructor
  · intro h
    exact ⟨(tagNumEx_realize V).mp (h _ (by simp [tagAxioms])),
      (tagStrEx_realize V).mp (h _ (by simp [tagAxioms])),
      (tagZero_realize V).mp (h _ (by simp [tagAxioms])),
      (tagOne_realize V).mp (h _ (by simp [tagAxioms])),
      (tagAdd_realize V).mp (h _ (by simp [tagAxioms])),
      (tagMul_realize V).mp (h _ (by simp [tagAxioms])),
      (tagLen_realize V).mp (h _ (by simp [tagAxioms]))⟩
  · intro h φ hφ
    simp only [tagAxioms,Set.mem_setOf_eq,List.mem_cons] at hφ
    rcases hφ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hf
    · exact (tagNumEx_realize V).mpr h.numExists
    · exact (tagStrEx_realize V).mpr h.strExists
    · exact (tagZero_realize V).mpr h.zero_num
    · exact (tagOne_realize V).mpr h.one_num
    · exact (tagAdd_realize V).mpr h.add_num
    · exact (tagMul_realize V).mpr h.mul_num
    · exact (tagLen_realize V).mpr h.len_num
    · simp at hf

#print axioms tagNumEx_realize
#print axioms tagStrEx_realize
#print axioms tagZero_realize
#print axioms tagOne_realize
#print axioms tagAdd_realize
#print axioms tagMul_realize
#print axioms tagLen_realize
#print axioms tagAxioms_models_iff
end
end ATG.LiteralFOL
