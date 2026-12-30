import GeoCutPVModelRecursion1101

/-! Actual binary conditional and basic Boolean/bit primitives in
arbitrary models of the printed arithmetic plus ordinary open induction.
This is part of the missing C1100 internal checker-correctness bridge. -/
namespace ATG.GeoCutPVModelBool1101
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL
open ATG.BinaryPVSelect ATG.BinaryPVNamedPower ATG.BinaryPVGrammarBits
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelRecursion1101
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def chooseM (M:Structure)(s a b:M.Carrier):M.Carrier:=M.func chooseCode (extend s ![a,b])

theorem choose_zero (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):
    chooseM M (zeroM M) a b=b:=by
  unfold chooseM chooseCode
  rw [notation_zeroM M h]
  · exact model_compose M h _ _
  · rw [model_compose M h,model_compose M h,value_addM]
    exact add_ge_right M h hi a b

theorem choose_even (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b y:M.Carrier)(hy:y≠zeroM M):
    chooseM M (mulM M (twoM M) y) a b=a:=by
  unfold chooseM chooseCode
  rw [notation_evenM M h _ _ _ _ _ _ hy]
  · exact model_compose M h _ _
  · rw [model_compose M h,model_compose M h,value_addM]
    exact add_ge_left M h hi a b

theorem choose_odd (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b y:M.Carrier):
    chooseM M (succM M (mulM M (twoM M) y)) a b=a:=by
  unfold chooseM chooseCode
  rw [notation_oddM M h]
  · exact model_compose M h _ _
  · rw [model_compose M h,model_compose M h,value_addM]
    exact add_ge_left M h hi a b

theorem choose_nonzero (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(s a b:M.Carrier)(hs:s≠zeroM M):chooseM M s a b=a:=by
  rcases nonzero_binary_cases M h s hs with ⟨y,hy,rfl⟩|⟨y,rfl⟩
  · exact choose_even M h hi _ _ _ hy
  · exact choose_odd M h hi _ _ _

theorem choose_exactM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(s a b:M.Carrier):
    chooseM M s a b=if s=zeroM M then b else a:=by
  classical
  by_cases hs:s=zeroM M
  · subst s;rw [if_pos rfl];exact choose_zero M h hi a b
  · rw [if_neg hs];exact choose_nonzero M h hi _ _ _ hs

theorem chooseT_exactM (M:Structure)(h:AxModel M)(hi:OpenINDModel M){n:Nat}(s a b:Term n)(x:Env M n):
    value M (chooseT s a b) x=if value M s x=zeroM M then value M b x else value M a x:=by
  classical
  have he:value M (chooseT s a b) x=chooseM M (value M s x) (value M a x) (value M b x):=by
    change M.func chooseCode _=M.func chooseCode _;congr 1;funext i;fin_cases i <;>rfl
  rw [he,choose_exactM M h hi]

def unaryM (M:Structure)(f:Code 1)(a:M.Carrier):M.Carrier:=M.func f (extend a Fin.elim0)
def notM (M:Structure)(a:M.Carrier):M.Carrier:=unaryM M notCode a

theorem not_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M):notM M (zeroM M)=oneM M:=by
  unfold notM unaryM notCode
  rw [notation_zeroM M h]
  · rw [model_compose M h,value_oneM]
  · rw [model_compose M h,model_compose M h,value_oneM,value_oneM]
    exact le_reflM M h hi _

theorem not_nonzeroM (M:Structure)(h:AxModel M)(a:M.Carrier)(ha:a≠zeroM M):notM M a=zeroM M:=by
  rcases nonzero_binary_cases M h a ha with ⟨y,hy,rfl⟩|⟨y,rfl⟩
  · unfold notM unaryM notCode
    rw [notation_evenM M h _ _ _ _ _ _ hy]
    · rw [model_compose M h,value_zM]
    · rw [model_compose M h,model_compose M h,value_zM,value_oneM]; exact zero_leM M h _
  · unfold notM unaryM notCode
    rw [notation_oddM M h]
    · rw [model_compose M h,value_zM]
    · rw [model_compose M h,model_compose M h,value_zM,value_oneM]; exact zero_leM M h _

theorem not_exactM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):notM M a=if a=zeroM M then oneM M else zeroM M:=by
  classical
  by_cases ha:a=zeroM M
  · subst a;rw [if_pos rfl];exact not_zeroM M h hi
  · rw [if_neg ha];exact not_nonzeroM M h _ ha

def nzM (M:Structure)(a:M.Carrier):M.Carrier:=unaryM M nzCode a

theorem notTerm_model (M:Structure){n:Nat}(t:Term n)(x:Env M n):value M (notT t) x=notM M (value M t x):=by
  change M.func notCode _=M.func notCode _;congr 1;funext i;fin_cases i;rfl

theorem nz_exactM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):nzM M a=if a=zeroM M then zeroM M else oneM M:=by
  classical
  unfold nzM unaryM nzCode
  rw [model_compose M h,notTerm_model,notTerm_model,not_exactM M h hi,not_exactM M h hi]
  change (if (if a=zeroM M then oneM M else zeroM M)=zeroM M then oneM M else zeroM M)=_
  by_cases ha:a=zeroM M <;> simp [ha,one_ne_zero M h]

def lsbM (M:Structure)(a:M.Carrier):M.Carrier:=unaryM M lsbCode a

theorem lsb_zeroM (M:Structure)(h:AxModel M):lsbM M (zeroM M)=zeroM M:=by
  unfold lsbM unaryM lsbCode
  rw [notation_zeroM M h]
  · rfl
  · rw [model_compose M h,value_oneM];exact zero_leM M h _

theorem lsb_evenM (M:Structure)(h:AxModel M)(y:M.Carrier)(hy:y≠zeroM M):
    lsbM M (mulM M (twoM M) y)=zeroM M:=by
  unfold lsbM unaryM lsbCode
  rw [notation_evenM M h _ _ _ _ _ _ hy]
  · rw [model_compose M h,value_zM]
  · rw [model_compose M h,model_compose M h,value_zM,value_oneM];exact zero_leM M h _

theorem lsb_oddM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(y:M.Carrier):
    lsbM M (succM M (mulM M (twoM M) y))=oneM M:=by
  unfold lsbM unaryM lsbCode
  rw [notation_oddM M h]
  · rw [model_compose M h,value_oneM]
  · rw [model_compose M h,model_compose M h,value_oneM,value_oneM];exact le_reflM M h hi _

theorem lsb_even_allM (M:Structure)(h:AxModel M)(y:M.Carrier):lsbM M (mulM M (twoM M) y)=zeroM M:=by
  by_cases hy:y=zeroM M
  · rw [hy,mul_zeroM M h,lsb_zeroM M h]
  · exact lsb_evenM M h _ hy

theorem lsb_booleanM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):lsbM M a=zeroM M∨lsbM M a=oneM M:=by
  rcases binary_cases M h a with he|ho
  · left;rw [he,lsb_even_allM M h]
  · right;rw [ho,lsb_oddM M h hi]

theorem bit_model (M:Structure)(h:AxModel M)(a j:M.Carrier):M.func bitCode ![a,j]=lsbM M (mspM M a j):=by
  unfold bitCode
  rw [model_compose M h]
  change M.func lsbCode (fun _=>value M (ms (.var 0) (.var 1)) ![a,j])=_
  rw [value_mspM]
  change M.func lsbCode (fun _=>mspM M a j)=M.func lsbCode (extend (mspM M a j) Fin.elim0)
  congr 1;funext i;fin_cases i;rfl

theorem bit_booleanM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a j:M.Carrier):
    M.func bitCode ![a,j]=zeroM M∨M.func bitCode ![a,j]=oneM M:=by
  rw [bit_model M h];exact lsb_booleanM M h hi _

#print axioms choose_exactM
#print axioms not_exactM
#print axioms nz_exactM
#print axioms bit_booleanM
end
end ATG.GeoCutPVModelBool1101
