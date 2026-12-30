import Std
namespace L1802

theorem restorePass (First Second : Prop) (a : First) (w : Second) : First ∧ Second := ⟨a,w⟩

theorem margin (L m n : Nat) (h : m+n+2<L) : m+1<L := by omega

theorem twoErasedMargins (B C m n : Nat) (b : m+n+2<B) (c : m+n+2<C) : m+1<B ∧ m+1<C := by omega

theorem protectedPrefix (Old Safe Next : Prop) (h : Old → Safe) (g : Safe → Next) (o : Old) : Next := g (h o)

theorem winningContradiction (A B C : Prop) (win : ¬(A∧B∧C)) (a : A) (b : B) (c : C) : False := win ⟨a,b,c⟩

#print axioms restorePass
#print axioms margin
#print axioms twoErasedMargins
#print axioms protectedPrefix
#print axioms winningContradiction
end L1802
