import BinaryPVGrammarBits

/-! Semantic pullback of the actual closed grammar sentences to the one
binary carrier. Each formerly numeric binder denotes the length of a
binary word and each formerly string binder denotes its canonical bits.
This establishes exact quantifier/record mapping; the bounded-matrix
syntax compiler into literal one-sorted PV terms is a separate step. -/
namespace ATG.BinaryPVGrammarProjection
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits ATG.CanonicalStrings
open ATG.TwoSorted FullFormula
noncomputable section

def binaryHolds (n s:Nat→BNum) : FullFormula→Prop
  | .bounded p=>Eval canonicalCut (lengthOf ∘ n) (toStr ∘ s) p
  | .falsum=>False
  | .truth=>True
  | .and p q=>binaryHolds n s p∧binaryHolds n s q
  | .or p q=>binaryHolds n s p∨binaryHolds n s q
  | .implies p q=>binaryHolds n s p→binaryHolds n s q
  | .not p=>¬binaryHolds n s p
  | .allN p=>∀x:BNum,binaryHolds (push x n) s p
  | .someN p=>∃x:BNum,binaryHolds (push x n) s p
  | .allS p=>∀x:BNum,binaryHolds n (push x s) p
  | .someS p=>∃x:BNum,binaryHolds n (push x s) p

theorem map_push {A B:Type}(f:A→B)(x:A)(r:Nat→A):f∘push x r=push (f x) (f∘r):=by
  funext j;cases j <;>rfl

theorem binaryHolds_exact (p:FullFormula)(n s:Nat→BNum):
    binaryHolds n s p↔Holds canonicalCut (lengthOf∘n) (toStr∘s) p:=by
  induction p generalizing n s with
  | bounded=>rfl
  | falsum=>rfl
  | truth=>rfl
  | and p q hp hq=>simp only [binaryHolds,Holds,hp,hq]
  | or p q hp hq=>simp only [binaryHolds,Holds,hp,hq]
  | implies p q hp hq=>simp only [binaryHolds,Holds,hp,hq]
  | not p hp=>simp only [binaryHolds,Holds,hp]
  | allN p hp=>
    simp only [binaryHolds,Holds,hp,map_push]
    constructor
    · intro h a;obtain ⟨x,rfl⟩:=lengthOf_surjective a;exact h x
    · intro h x;exact h (lengthOf x)
  | someN p hp=>
    simp only [binaryHolds,Holds,hp,map_push]
    constructor
    · rintro ⟨x,hx⟩;exact ⟨lengthOf x,hx⟩
    · rintro ⟨a,ha⟩;obtain ⟨x,rfl⟩:=lengthOf_surjective a;exact ⟨x,ha⟩
  | allS p hp=>
    simp only [binaryHolds,Holds,hp,map_push]
    constructor
    · intro h a;obtain ⟨x,rfl⟩:=toStr_surjective a;exact h x
    · intro h x;exact h (toStr x)
  | someS p hp=>
    simp only [binaryHolds,Holds,hp,map_push]
    constructor
    · rintro ⟨x,hx⟩;exact ⟨toStr x,hx⟩
    · rintro ⟨a,ha⟩;obtain ⟨x,rfl⟩:=toStr_surjective a;exact ⟨x,ha⟩

theorem binary_N_total_false (n s:Nat→BNum):¬binaryHolds n s ATG.GrammarClosed.N_total:=by
  intro h
  exact (ATG.GrammarClosed.N_total_semantics _ _ _).mp ((binaryHolds_exact _ _ _).mp h) ATG.GrammarClosed.cut_total_true

theorem binary_N_fail_false (n s:Nat→BNum):¬binaryHolds n s ATG.GrammarClosed.N_fail:=by
  intro h
  exact ATG.GrammarClosed.cut_fail_false ((ATG.GrammarClosed.N_fail_semantics _ _ _).mp ((binaryHolds_exact _ _ _).mp h))

theorem binary_N_tree_false (n s:Nat→BNum):¬binaryHolds n s ATG.GrammarClosedTree.N_tree:=by
  intro h
  exact (ATG.GrammarClosedTree.N_tree_semantics _ _ _).mp ((binaryHolds_exact _ _ _).mp h) ATG.GrammarClosedTree.cut_tree_total_true

#print axioms map_push
#print axioms binaryHolds_exact
#print axioms binary_N_total_false
#print axioms binary_N_fail_false
#print axioms binary_N_tree_false
end
end ATG.BinaryPVGrammarProjection
