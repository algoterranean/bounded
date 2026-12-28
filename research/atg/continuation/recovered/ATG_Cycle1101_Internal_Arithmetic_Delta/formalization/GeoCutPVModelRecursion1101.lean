import GeoCutPVModelArith1101

/-! Internal bounded notation-recursion equations in arbitrary axiom models.
The caps are hypotheses exactly as in the printed defining axioms. -/
namespace ATG.GeoCutPVModelRecursion1101
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVDefiningAxioms ATG.BinaryPVOpenInduction
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101
noncomputable section
set_option maxHeartbeats 3000000

theorem appY_model (M:Structure){n:Nat}(f:Code (n+1))(t:Term (n+1))(y:M.Carrier)(x:Env M n):
    value M (appY f t) (extend y x)=M.func f (extend (value M t (extend y x)) x):=by
  change M.func f _=_;congr 1;funext j;cases j using Fin.cases <;>rfl

theorem appStep_model (M:Structure){n:Nat}(f:Code (n+2))(u v:Term (n+1))(y:M.Carrier)(x:Env M n):
    value M (appStep f u v) (extend y x)=M.func f (extend (value M u (extend y x)) (extend (value M v (extend y x)) x)):=by
  change M.func f _=_;congr 1;funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases <;>rfl

theorem appBase_model (M:Structure){n:Nat}(g:Code n)(y:M.Carrier)(x:Env M n):
    value M (appBase g) (extend y x)=M.func g x:=rfl

theorem notation_zeroM (M:Structure)(h:AxModel M){n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))(x:Env M n)
    (hb:M.le (M.func g x) (M.func b (extend (zeroM M) x))):
    M.func (.notation g h0 h1 b) (extend (zeroM M) x)=M.func g x:=by
  let f:=Code.notation g h0 h1 b
  let p:OpenFormula (n+1):=.imp (.le (appBase g) (appY b z)) (.eq (appY f z) (appBase g))
  have hp:p∈notationAxioms g h0 h1 b:=by simp [p,f,notationAxioms]
  have hx:=h _ (.notation g h0 h1 b p hp) (extend (zeroM M) x)
  change (M.le (value M (appBase g) _) (value M (appY b z) _)→value M (appY f z) _=value M (appBase g) _) at hx
  simp only [appBase_model,appY_model,value_zM] at hx
  exact hx hb

theorem notation_evenM (M:Structure)(h:AxModel M){n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
    (x:Env M n)(y:M.Carrier)(hy:y≠zeroM M)
    (hb:M.le (M.func h0 (extend (M.func (.notation g h0 h1 b) (extend y x)) (extend y x)))
      (M.func b (extend (mulM M (twoM M) y) x))):
    M.func (.notation g h0 h1 b) (extend (mulM M (twoM M) y) x)=
      M.func h0 (extend (M.func (.notation g h0 h1 b) (extend y x)) (extend y x)):=by
  let f:=Code.notation g h0 h1 b
  let v:=yVar n
  let fy:=appY f v
  let heven:=appStep h0 fy v
  let even:=mul two v
  let p:OpenFormula (n+1):=.imp (.and (.not (.eq v z)) (.le heven (appY b even))) (.eq (appY f even) heven)
  have hp:p∈notationAxioms g h0 h1 b:=by simp [p,f,v,fy,heven,even,notationAxioms]
  have hx:=h _ (.notation g h0 h1 b p hp) (extend y x)
  change (value M v (extend y x)≠value M z (extend y x)∧
    M.le (value M heven (extend y x)) (value M (appY b even) (extend y x)))→
      value M (appY f even) (extend y x)=value M heven (extend y x) at hx
  simp only [heven,fy,even,appY_model,appStep_model,value_zM,value_mulM,value_twoM] at hx
  exact hx ⟨hy,hb⟩

theorem notation_oddM (M:Structure)(h:AxModel M){n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
    (x:Env M n)(y:M.Carrier)
    (hb:M.le (M.func h1 (extend (M.func (.notation g h0 h1 b) (extend y x)) (extend y x)))
      (M.func b (extend (succM M (mulM M (twoM M) y)) x))):
    M.func (.notation g h0 h1 b) (extend (succM M (mulM M (twoM M) y)) x)=
      M.func h1 (extend (M.func (.notation g h0 h1 b) (extend y x)) (extend y x)):=by
  let f:=Code.notation g h0 h1 b
  let v:=yVar n
  let fy:=appY f v
  let hodd:=appStep h1 fy v
  let odd:=succ (mul two v)
  let p:OpenFormula (n+1):=.imp (.le hodd (appY b odd)) (.eq (appY f odd) hodd)
  have hp:p∈notationAxioms g h0 h1 b:=by simp [p,f,v,fy,hodd,odd,notationAxioms]
  have hx:=h _ (.notation g h0 h1 b p hp) (extend y x)
  change (M.le (value M hodd (extend y x)) (value M (appY b odd) (extend y x)))→
      value M (appY f odd) (extend y x)=value M hodd (extend y x) at hx
  simp only [hodd,fy,odd,appY_model,appStep_model,value_succM,value_mulM,value_twoM] at hx
  exact hx hb

/-- The genuine input bit decomposition, stated without appealing to
standard arithmetic. Nonzero even inputs have a nonzero predecessor. -/
theorem nonzero_binary_cases (M:Structure)(h:AxModel M)(a:M.Carrier)(ha:a≠zeroM M):
    (∃ y,y≠zeroM M∧a=mulM M (twoM M) y)∨(∃ y,a=succM M (mulM M (twoM M) y)):=by
  rcases binary_cases M h a with he|ho
  · left;refine ⟨mspM M a (oneM M),?_,he⟩
    intro hz;rw [hz,mul_zeroM M h] at he;exact ha he
  · exact Or.inr ⟨_,ho⟩

#print axioms notation_zeroM
#print axioms notation_evenM
#print axioms notation_oddM
#print axioms nonzero_binary_cases
end
end ATG.GeoCutPVModelRecursion1101
