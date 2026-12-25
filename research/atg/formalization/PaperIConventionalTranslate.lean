import PaperIConventionalDecode
import PaperIHardPathCNF

/-! Exact same-index re-encoding from the actual PNP frozen arithmetic CNF.
Each native literal costs three times as many bits as its frozen unary
literal; opening plus closing a native clause costs six versus two. -/
namespace PaperI.ConventionalDecode
open PNP.Strings PNP.Problems
open PNP.Intuitionistic.SATArithmetic
open ATG.PaperII
abbrev convertLiteral (l : PNP.Problems.CNF.Literal) : ATG.PaperII.Literal :=
  ⟨l.index,l.positive⟩
def convertClause (c : C) : List ATG.PaperII.Literal := c.map convertLiteral
def convertFormula (f : F) : ATG.PaperII.CNF := f.map convertClause

theorem width_exact (f : F) : formulaWidth (convertFormula f)=f.variables := by
  have h (b:Nat) : formulaWidth (convertFormula f)≤b ↔ f.Bounded b := by
    rw [PaperI.HardNative.formulaWidth_iff]
    simp only [convertFormula,convertClause,List.mem_map,forall_exists_index,
      and_imp,forall_apply_eq_imp_iff₂,convertLiteral]
    unfold PNP.Problems.CNF.Formula.Bounded PNP.Problems.CNF.Clause.Bounded
    simp only [Nat.add_one_le_iff]
  apply Nat.le_antisymm
  · exact (h _).mpr f.bounded_variables
  · have hb := (h _).mp (Nat.le_refl _)
    clear h
    generalize hk:formulaWidth (convertFormula f)=k at hb ⊢
    clear hk
    induction f with
    | nil => exact Nat.zero_le _
    | cons c f ih =>
      have hh:=formula_cons_bound.mp hb
      simp only [PNP.Problems.CNF.Formula.variables,max_le_iff]
      constructor
      · clear ih hb
        induction c with
        | nil => exact Nat.zero_le _
        | cons l c ih =>
          have h:=clause_cons_bound.mp hh.1
          exact max_le (by omega) (ih ⟨h.2,hh.2⟩)
      · exact ih hh.2

theorem converted_lit_length (l : PNP.Problems.CNF.Literal) :
    (encodeLiteral (convertLiteral l)).length=3*(CNFEncoding.literal l).length := by
  rw [CNFEncoding.literal_length]
  cases l with
  | mk j p =>
    cases p <;> simp [encodeLiteral,convertLiteral,tokenPos,tokenNeg,tokenStroke,tokenEnd,List.length_flatten,List.map_replicate] <;> omega

theorem converted_clause_core_length (c : C) :
    ((convertClause c).map encodeLiteral).flatten.length=3*(CNFEncoding.literals c).length := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [convertClause,List.map_cons,List.flatten_cons,List.length_append]
    rw [converted_lit_length]
    change _+((convertClause c).map encodeLiteral).flatten.length=_
    rw [ih]
    simp [CNFEncoding.literals,Nat.mul_add]

theorem converted_clause_length (c : C) :
    (encodeClause (convertClause c)).length=3*((CNFEncoding.literals c).length+2) := by
  simp only [encodeClause,List.length_append,converted_clause_core_length]
  simp [tokenOpen,tokenClose]
  omega

theorem converted_formula_core_length (f : F) :
    ((convertFormula f).map encodeClause).flatten.length=3*(CNFEncoding.clauses f).length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [convertFormula,List.map_cons,List.flatten_cons,List.length_append]
    rw [converted_clause_length]
    change _+((convertFormula f).map encodeClause).flatten.length=_
    rw [ih]
    simp [CNFEncoding.clauses,Nat.mul_add]
    omega

theorem converted_formula_length (f : F) :
    (encodeCNF (convertFormula f)).length=3*(CNFEncoding.clauses f).length+1 := by
  simp only [encodeCNF,List.length_append,converted_formula_core_length,List.length_cons,List.length_nil]

theorem decode_actual_length {s : Nat} {c : C} {f g : F} {w : BitString}
    (h:Decoded s c f w g) :
    (CNFEncoding.clauses g).length+2 =
      (CNFEncoding.clauses f).length+(CNFEncoding.literals c).length+w.length := by
  induction h with
  | finish => simp [CNFEncoding.literals]
  | close h ih => simp [CNFEncoding.clauses,CNFEncoding.literals] at ih ⊢; omega
  | lit hj h ih =>
    simp [CNFEncoding.literals,CNFEncoding.literal_length,VerifierToken.tag] at ih ⊢
    split <;> simp_all <;> omega

theorem decode_native_size {w : BitString} {g : F} (h:Decoded 0 [] [] w g) :
    (encodeCNF (convertFormula g)).length+5=3*w.length := by
  have hh:=decode_actual_length h
  simp [CNFEncoding.clauses,CNFEncoding.literals] at hh
  rw [converted_formula_length]
  omega

#print axioms width_exact
#print axioms converted_lit_length
#print axioms converted_formula_length
#print axioms decode_actual_length
#print axioms decode_native_size
end PaperI.ConventionalDecode
