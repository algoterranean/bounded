import PaperII
namespace Encoding2863
open ATG.PaperII ATG.PaperII.Selector

def leftClause : List Literal → Option (List Literal)
 | [] => none
 | x::xs => if x.positive then some xs else none

def decodeLeft (h : CNF) : CNF := h.dropLast.filterMap leftClause

theorem syntactic_left_inverse (f g : CNF) : decodeLeft (disj f g) = f := by
  unfold decodeLeft disj
  rw [List.dropLast_concat, List.filterMap_append]
  have h1 : List.filterMap leftClause (f.map (fun c => sel f g true :: c)) = f := by
    rw [List.filterMap_map]
    simp [Function.comp_def,leftClause,sel]
  have h2 : List.filterMap leftClause (g.map (fun c => sel f g false :: c)) = [] := by
    rw [List.filterMap_map]
    simp [Function.comp_def,leftClause,sel]
  rw [h1,h2,List.append_nil]

def unsat (g : CNF) : Prop := ∀ b : Word,
    RawParser.verify (encodeCNF g) (b ++ [true]) = false

def reverseCorrect (g : CNF) : Prop := ∀ f : CNF, ∀ a : Word,
    RawParser.verify (encodeCNF (disj f g)) (a ++ [true]) = true →
    RawParser.verify (encodeCNF f) (a.take (formulaWidth f) ++ [true]) = true

theorem forward_always (f g : CNF) (a : Word)
    (ha : RawParser.verify (encodeCNF f) (a++[true]) = true) :
    RawParser.verify (encodeCNF (disj f g)) (inject a (idx f g) false ++ [true]) = true :=
  marked_disj_inject_left f g a ha

theorem false_clause (a : Word) :
    RawParser.verify (encodeCNF ([[]] : CNF)) (a ++ [true]) = false := by
  simp [marked_exact,semanticVerify]

theorem reverse_iff_unsat (g : CNF) : reverseCorrect g ↔ unsat g := by
  constructor
  · intro h b
    by_cases hb : RawParser.verify (encodeCNF g) (b++[true]) = true
    · have hp := marked_disj_inject_right ([[]] : CNF) g b hb
      have hc := h ([[]] : CNF) (inject b (idx ([[]] : CNF) g) true) hp
      rw [false_clause] at hc
      contradiction
    · cases he : RawParser.verify (encodeCNF g) (b++[true]) <;> simp_all
  · intro h f a ha
    rcases marked_disj_extract f g a ha with hf|hg
    · exact hf
    · have h' := h (a.take (formulaWidth g))
      rw [h'] at hg
      contradiction

theorem family_reverse_iff (G : Nat → CNF) :
    (∀ n, reverseCorrect (G n)) ↔ ∀ n, unsat (G n) := by
  constructor <;> intro h n
  · exact (reverse_iff_unsat _).mp (h n)
  · exact (reverse_iff_unsat _).mpr (h n)

#print axioms syntactic_left_inverse
#print axioms forward_always
#print axioms false_clause
#print axioms reverse_iff_unsat
#print axioms family_reverse_iff
end Encoding2863
