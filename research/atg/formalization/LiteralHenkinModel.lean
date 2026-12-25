import LiteralHenkinEquality

set_option linter.unusedVariables false
namespace ATG.TwoSorted
open FullFormula
namespace HenkinState
variable {T : Theory} (S : HenkinState T)

def mkN (a : NTerm) : Quotient S.numSetoid := Quotient.mk _ a
def mkS (i : Nat) : Quotient S.strSetoid := Quotient.mk _ i

def model : Model.{0,0} where
  Num := Quotient S.numSetoid
  Str := Quotient S.strSetoid
  zero := S.mkN .zero
  one := S.mkN .one
  add := fun x y=>Quotient.liftOn₂ x y (fun a b=>S.mkN (.add a b))
    (fun a b c d h1 h2=>Quotient.sound (S.addCongr h1 h2))
  mul := fun x y=>Quotient.liftOn₂ x y (fun a b=>S.mkN (.mul a b))
    (fun a b c d h1 h2=>Quotient.sound (S.mulCongr h1 h2))
  length := fun x=>Quotient.liftOn x (fun i=>S.mkN (.length i))
    (fun i j h=>Quotient.sound (S.lengthCongr h))
  le := fun x y=>Quotient.liftOn₂ x y (fun a b=>S.has (leAt a b))
    (fun a b c d h1 h2=>propext ⟨S.leTransport h1 h2,S.leTransport (S.nSymm h1) (S.nSymm h2)⟩)
  bit := fun x y=>Quotient.liftOn₂ x y (fun a i=>S.has (bitAt a i))
    (fun a i b j h1 h2=>propext ⟨S.bitTransport h1 h2,S.bitTransport (S.nSymm h1) (S.sSymm h2)⟩)

def numEnv (a : NSub) : NEnv S.model := S.mkN ∘ a
def strEnv (b : SSub) : SEnv S.model := S.mkS ∘ b

theorem mkN_eq (a b : NTerm) : S.mkN a=S.mkN b ↔ S.nEq a b :=
  ⟨fun h=>Quotient.exact h,fun h=>Quotient.sound (s:=S.numSetoid) h⟩

theorem mkS_eq (i j : Nat) : S.mkS i=S.mkS j ↔ S.sEq i j :=
  ⟨fun h=>Quotient.exact h,fun h=>Quotient.sound (s:=S.strSetoid) h⟩

theorem term_realize (t : NTerm) (a : NSub) (b : SSub) :
    evalTerm S.model (S.numEnv a) (S.strEnv b) t=S.mkN (subTerm a b t) := by
  induction t with
  | var | zero | one | length=>rfl
  | add x y ih jh | mul x y ih jh=>
    simp only [evalTerm,subTerm,ih,jh]
    rfl

theorem numEnv_push (a : NSub) (t : NTerm) :
    push (S.mkN t) (S.numEnv a)=S.numEnv (push t a) := by
  funext i;cases i <;> rfl

theorem strEnv_push (b : SSub) (i : Nat) :
    push (S.mkS i) (S.strEnv b)=S.strEnv (push i b) := by
  funext j;cases j <;> rfl

theorem instN_subst_lift (p : FullFormula) (a : NSub) (b : SSub) (t : NTerm) :
    instN (subst (liftNN a) b p) t=subst (push t a) b p := by
  unfold instN
  rw [subst_comp]
  congr 1
  funext i
  cases i with
  | zero=>rfl
  | succ i=>exact undo_liftTermN (a i) t

theorem instS_subst_lift (p : FullFormula) (a : NSub) (b : SSub) (i : Nat) :
    instS (subst (liftSN a) (liftSS b) p) i=subst a (push i b) p := by
  unfold instS
  rw [subst_comp]
  congr 1
  · funext j; exact undo_liftTermS (a j) i
  · funext j; cases j <;> rfl

end HenkinState
end ATG.TwoSorted
#print axioms ATG.TwoSorted.HenkinState.model
#print axioms ATG.TwoSorted.HenkinState.term_realize
#print axioms ATG.TwoSorted.HenkinState.instN_subst_lift
#print axioms ATG.TwoSorted.HenkinState.instS_subst_lift
