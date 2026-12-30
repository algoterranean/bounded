import NativeDense
namespace D2578
open NativeERSound2537 D2570

-- Exactly the original positive variable-number bound in bit-index form.
def literalOK (n j:Nat):Prop:=2≤j ∧ j<2*(n+1)
theorem literalOK_iff (n:Nat)(p:Lit):literalOK n (index p) ↔ 0<p.1 ∧ p.1≤n:=by
  obtain ⟨v,b⟩:=p
  cases b <;> simp [literalOK,index] <;> omega

theorem bounded_mask_iff (n:Nat)(C:Clause):
  bounded n C=true ↔ ∀ j,(clauseMask C).testBit j=true → literalOK n j:=by
  simp only [bounded,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h j hj
    obtain ⟨p,hp,he⟩:=(clauseMask_bit C j).mp hj
    rw [←he,literalOK_iff]
    exact h p hp
  · intro h p hp
    exact (literalOK_iff n p).mp (h (index p) ((mask_literal C p).mpr hp))

-- The new literal index z has width 2z. A single fresh definition
-- inserts exactly the three masks below, not one untrusted compound row.
def extClauses (z:Nat)(a b:Lit):List Clause:=
  [[(z,false),a],[(z,false),b],[(z,true),NativeERSound2537.flip a,NativeERSound2537.flip b]]

def exactExtension (n z a b:Nat)(C D E:Nat):Prop:=
  z=n+1 ∧ literalOK n a ∧ literalOK n b ∧
  (∀ j,C.testBit j=true ↔ j=2*z ∨ j=a) ∧
  (∀ j,D.testBit j=true ↔ j=2*z ∨ j=b) ∧
  (∀ j,E.testBit j=true ↔ j=2*z+1 ∨ j=opposite a ∨ j=opposite b)

theorem native_extension_exact (n z:Nat)(db:List Clause)(a b:Lit):
  step (n,db) (.extension z a b)=some (z,db++extClauses z a b) ↔
  exactExtension n z (index a) (index b)
    (clauseMask [(z,false),a]) (clauseMask [(z,false),b])
    (clauseMask [(z,true),NativeERSound2537.flip a,NativeERSound2537.flip b]) :=by
  have e1:∀ j,(clauseMask [(z,false),a]).testBit j=true ↔ j=2*z ∨ j=index a:=by
    intro j; simp only [clauseMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,Nat.zero_testBit,Bool.false_eq_true,or_false];
    change (2*z=j ∨ _ ) ↔ _;omega
  have e2:∀ j,(clauseMask [(z,false),b]).testBit j=true ↔ j=2*z ∨ j=index b:=by
    intro j; simp only [clauseMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,Nat.zero_testBit,Bool.false_eq_true,or_false];
    change (2*z=j ∨ _ ) ↔ _;omega
  have e3:∀ j,(clauseMask [(z,true),NativeERSound2537.flip a,NativeERSound2537.flip b]).testBit j=true ↔
      j=2*z+1 ∨ j=opposite (index a) ∨ j=opposite (index b):=by
    intro j
    rw [←index_flip,←index_flip]
    simp only [clauseMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,Nat.zero_testBit,Bool.false_eq_true,or_false]
    change (2*z+1=j ∨ _) ↔ _;omega
  simp [step,extClauses,exactExtension,e1,e2,e3,literalOK_iff,bounded,Bool.and_eq_true,and_assoc]

#print axioms literalOK_iff
#print axioms bounded_mask_iff
#print axioms native_extension_exact
end D2578
