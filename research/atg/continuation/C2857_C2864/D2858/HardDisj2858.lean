import PaperII
namespace D2858
open ATG.PaperII ATG.PaperII.Selector

theorem genuine_positive_project (f g : CNF) (a : Word)
    (hneg : ∀ b, RawParser.verify (encodeCNF g) (b++[true]) = false)
    (ha : RawParser.verify (encodeCNF (disj f g)) (a++[true]) = true) :
    RawParser.verify (encodeCNF f) ((a.take (formulaWidth f))++[true]) = true := by
  rcases marked_disj_extract f g a ha with h|h
  · exact h
  · have hh := hneg (a.take (formulaWidth g))
    simp_all

theorem genuine_wrong_no_transport (f g : CNF) (a : Word)
    (hno : RawParser.verify (encodeCNF (disj f g))
      (inject a (idx f g) false++[true]) = false) :
    RawParser.verify (encodeCNF f) (a++[true]) = false := by
  cases h : RawParser.verify (encodeCNF f) (a++[true])
  · rfl
  · have hh := marked_disj_inject_left f g a h
    simp_all

theorem hard_disj_unsat (f g : CNF)
    (h : ∀ a, semanticVerify (disj f g) a = false) :
    ∀ a, semanticVerify g a = false := by
  intro a
  cases ha : semanticVerify g a
  · rfl
  · have ht := disj_inject_right f g a ha
    have hh := h (inject a (idx f g) true)
    simp_all

theorem proof_size_transport {P Q : Type} (ps : P→Nat) (qs : Q→Nat)
    (translate : P→Q) (limit cost : Nat)
    (hbound : ∀ p, qs (translate p) ≤ ps p + cost)
    (hard : ∀ q, limit ≤ qs q) :
    ∀ p, limit ≤ ps p + cost :=
  fun p => Nat.le_trans (hard (translate p)) (hbound p)

#print axioms genuine_positive_project
#print axioms genuine_wrong_no_transport
#print axioms hard_disj_unsat
#print axioms proof_size_transport
end D2858
