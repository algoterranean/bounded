import Std

theorem and_congruence (a b c d : Bool) (h1 : a = b) (h2 : c = d) :
    (a && c) = (b && d) := by rw [h1,h2]

theorem not_congruence (a b : Bool) (h : a = b) :
    (!a) = (!b) := by rw [h]

theorem xnor_equivalence (a b : Bool) (e : Bool)
    (he : e = (a == b)) (hu : e = true) :
    a = b := by
  rw [hu] at he
  exact (beq_iff_eq.mp he.symm)

theorem coherence_outputs {I O : Type} (a b : I) (x y : O)
    (coherent : a = b → x = y) (h : a = b) :
    x = y := coherent h

#print axioms and_congruence
#print axioms not_congruence
#print axioms xnor_equivalence
#print axioms coherence_outputs
