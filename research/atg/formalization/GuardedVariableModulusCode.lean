import GuardedRankCodeEnumeration
import GuardedNativeCodeOperations

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIINativeScanFormula ATGPaperIIINativeOnly ATGPaperIIIModSyntax
noncomputable section

inductive NTemplate where
  | zero | one | var : Nat→NTemplate | length : Nat→NTemplate
  | num : Nat→NTemplate | slot : Nat→NTemplate
  | add : NTemplate→NTemplate→NTemplate
  | mul : NTemplate→NTemplate→NTemplate

def evalNT (m : Nat) : NTemplate→NTerm
  | .zero=>.zero
  | .one=>.one
  | .var i=>.var i
  | .length i=>.length i
  | .num i=>natTerm i
  | .slot i=>natTerm (if i=0 then m else if i=1 then q m+2 else rankSize m)
  | .add a b=>.add (evalNT m a) (evalNT m b)
  | .mul a b=>.mul (evalNT m a) (evalNT m b)

theorem evalNT_code_prim (t : NTemplate) : Primrec (fun m=>godelTerm (evalNT m t)) := by
  have hq : Primrec (fun m=>q m+2) := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 24) Primrec.id) (Primrec.const 2)
  induction t with
  | zero => exact Primrec.const (godelTerm .zero)
  | one => exact Primrec.const (godelTerm .one)
  | var i => exact Primrec.const (godelTerm (.var i))
  | length i => exact Primrec.const (godelTerm (.length i))
  | num i => exact Primrec.const (godelTerm (natTerm i))
  | slot i =>
    by_cases h:i=0
    · subst i
      exact numeralCode_prim.of_eq (fun m=>by simp [evalNT,numeralCode_exact])
    · by_cases h1:i=1
      · subst i
        exact (numeralCode_prim.comp hq).of_eq (fun m=>by simp [evalNT,numeralCode_exact])
      · exact (numeralCode_prim.comp rankSize_prim).of_eq (fun m=>by simp [evalNT,h,h1,numeralCode_exact])
  | add a b ih iq => exact (tag2_prim 3).comp ih iq
  | mul a b ih iq => exact (tag2_prim 4).comp ih iq

inductive BTemplate where
  | rank
  | eq : NTemplate→NTemplate→BTemplate
  | le : NTemplate→NTemplate→BTemplate
  | bit : NTemplate→Nat→BTemplate
  | not : BTemplate→BTemplate
  | and : BTemplate→BTemplate→BTemplate
  | or : BTemplate→BTemplate→BTemplate
  | imp : BTemplate→BTemplate→BTemplate
  | allLE : NTemplate→BTemplate→BTemplate
  | someLE : NTemplate→BTemplate→BTemplate

def evalBT (m : Nat) : BTemplate→Formula
  | .rank=>fixedOne (trueIndices (rankRaw m)) (fun _=>.var 0) 0
  | .eq a b=>.eq (evalNT m a) (evalNT m b)
  | .le a b=>.le (evalNT m a) (evalNT m b)
  | .bit a i=>.bit (evalNT m a) i
  | .not p=>.not (evalBT m p)
  | .and p q=>.and (evalBT m p) (evalBT m q)
  | .or p q=>.or (evalBT m p) (evalBT m q)
  | .imp p q=>.implies (evalBT m p) (evalBT m q)
  | .allLE t p=>.allLE (evalNT m t) (evalBT m p)
  | .someLE t p=>.someLE (evalNT m t) (evalBT m p)

theorem evalBT_code_prim (t : BTemplate) : Primrec (fun m=>godelBound (evalBT m t)) := by
  induction t with
  | rank =>
    apply (fixedOneCode_prim.comp (trueIndices_prim.comp rankRaw_prim) (Primrec.const (godelTerm (.var 0)))).of_eq
    intro m
    exact fixedOneCode_exact _ (fun _=>.var 0) 0
  | eq a b=>exact (tag2_prim 2).comp (evalNT_code_prim a) (evalNT_code_prim b)
  | le a b=>exact (tag2_prim 4).comp (evalNT_code_prim a) (evalNT_code_prim b)
  | bit a i=>exact (tag2_prim 5).comp (evalNT_code_prim a) (Primrec.const i)
  | not p ih=>exact (tag1_prim 6).comp ih
  | and p q ih iq=>exact (tag2_prim 7).comp ih iq
  | or p q ih iq=>exact (tag2_prim 8).comp ih iq
  | imp p q ih iq=>exact (tag2_prim 9).comp ih iq
  | allLE a p ih=>exact (tag2_prim 10).comp (evalNT_code_prim a) ih
  | someLE a p ih=>exact (tag2_prim 11).comp (evalNT_code_prim a) ih

def nativeOnlyTemplate : BTemplate :=
.and (.and (.bit (.add (.slot 2) (.add (.mul (.add (.one) (.mul (.num 24) (.zero))) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 1)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 0))) (.one))))) (.mul (.num 24) (.zero)))) 1) (.and (.allLE (.var 0) (.someLE (.slot 0) (.and (.and (.le (.var 0) (.slot 0)) (.not (.eq (.var 0) (.slot 0)))) (.allLE (.slot 0) (.imp (.and (.le (.var 0) (.slot 0)) (.not (.eq (.var 0) (.slot 0)))) (.and (.imp (.bit (.add (.slot 2) (.add (.mul (.add (.one) (.mul (.num 24) (.var 2))) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))) (.mul (.num 24) (.var 0)))) 1) (.eq (.var 1) (.var 0))) (.imp (.eq (.var 1) (.var 0)) (.bit (.add (.slot 2) (.add (.mul (.add (.one) (.mul (.num 24) (.var 2))) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))) (.mul (.num 24) (.var 0)))) 1)))))))) (.allLE (.var 0) (.imp (.and (.le (.var 0) (.var 1)) (.not (.eq (.var 0) (.var 1)))) (.allLE (.slot 0) (.imp (.and (.le (.var 0) (.slot 0)) (.not (.eq (.var 0) (.slot 0)))) (.allLE (.slot 0) (.imp (.and (.le (.var 0) (.slot 0)) (.not (.eq (.var 0) (.slot 0)))) (.imp (.and (.bit (.add (.slot 2) (.add (.mul (.add (.one) (.mul (.num 24) (.var 2))) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))) (.mul (.num 24) (.var 1)))) 1) (.bit (.add (.slot 2) (.add (.mul (.add (.one) (.mul (.num 24) (.add (.var 2) (.one)))) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))) (.mul (.num 24) (.var 0)))) 1)) (.and (.imp (.bit (.var 2) 0) (.or (.and (.and (.le (.add (.var 1) (.one)) (.slot 0)) (.not (.eq (.add (.var 1) (.one)) (.slot 0)))) (.eq (.var 0) (.add (.var 1) (.one)))) (.and (.eq (.add (.var 1) (.one)) (.slot 0)) (.eq (.var 0) (.zero))))) (.imp (.not (.bit (.var 2) 0)) (.eq (.var 0) (.var 1))))))))))))) (.and (.le (.length 1) (.add (.add (.slot 2) (.mul (.add (.add (.one) (.mul (.num 24) (.var 0))) (.one)) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 1)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 0))) (.one)))))) (.one))) (.allLE (.add (.add (.slot 2) (.mul (.add (.add (.one) (.mul (.num 24) (.var 0))) (.one)) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 1)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 0))) (.one)))))) (.one)) (.imp (.and (.le (.var 0) (.add (.add (.slot 2) (.mul (.add (.add (.one) (.mul (.num 24) (.var 1))) (.one)) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 2)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 1))) (.one)))))) (.one))) (.not (.eq (.var 0) (.add (.add (.slot 2) (.mul (.add (.add (.one) (.mul (.num 24) (.var 1))) (.one)) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 2)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 1))) (.one)))))) (.one))))) (.and (.imp (.bit (.var 0) 1) (.or (.eq (.var 0) (.add (.slot 2) (.mul (.add (.add (.one) (.mul (.num 24) (.var 1))) (.one)) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 2)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 1))) (.one))))))) (.or (.rank) (.someLE (.add (.one) (.mul (.num 24) (.var 1))) (.someLE (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 3)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 2))) (.one)))) (.and (.and (.le (.var 0) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))) (.not (.eq (.var 0) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))))) (.and (.eq (.var 2) (.add (.slot 2) (.add (.mul (.var 1) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))) (.var 0)))) (.or (.or (.and (.eq (.var 1) (.zero)) (.eq (.var 0) (.zero))) (.someLE (.var 3) (.someLE (.num 23) (.someLE (.slot 0) (.and (.and (.le (.var 0) (.slot 0)) (.not (.eq (.var 0) (.slot 0)))) (.and (.or (.and (.le (.var 2) (.var 6)) (.not (.eq (.var 2) (.var 6)))) (.eq (.var 1) (.zero))) (.and (.eq (.var 4) (.add (.add (.one) (.mul (.num 24) (.var 2))) (.var 1))) (.and (.eq (.var 3) (.add (.mul (.num 24) (.var 0)) (.var 1))) (.or (.and (.and (.le (.var 1) (.num 6)) (.not (.eq (.var 1) (.num 6)))) (.bit (.add (.slot 2) (.add (.mul (.add (.one) (.mul (.num 24) (.var 2))) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 7)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 6))) (.one))))) (.mul (.num 24) (.var 0)))) 1)) (.and (.le (.num 6) (.var 1)) (.bit (.add (.slot 2) (.add (.mul (.add (.one) (.mul (.num 24) (.add (.var 2) (.one)))) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 7)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 6))) (.one))))) (.mul (.num 24) (.var 0)))) 1))))))))))) (.or (.eq (.var 0) (.add (.slot 1) (.var 1))) (.or (.eq (.var 0) (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2)))) (.or (.eq (.var 0) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one)))) (.eq (.var 0) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 6) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one)))))))))))))))) (.imp (.or (.eq (.var 0) (.add (.slot 2) (.mul (.add (.add (.one) (.mul (.num 24) (.var 1))) (.one)) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 2)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 1))) (.one))))))) (.or (.rank) (.someLE (.add (.one) (.mul (.num 24) (.var 1))) (.someLE (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 3)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 2))) (.one)))) (.and (.and (.le (.var 0) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))) (.not (.eq (.var 0) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))))) (.and (.eq (.var 2) (.add (.slot 2) (.add (.mul (.var 1) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))) (.var 0)))) (.or (.or (.and (.eq (.var 1) (.zero)) (.eq (.var 0) (.zero))) (.someLE (.var 3) (.someLE (.num 23) (.someLE (.slot 0) (.and (.and (.le (.var 0) (.slot 0)) (.not (.eq (.var 0) (.slot 0)))) (.and (.or (.and (.le (.var 2) (.var 6)) (.not (.eq (.var 2) (.var 6)))) (.eq (.var 1) (.zero))) (.and (.eq (.var 4) (.add (.add (.one) (.mul (.num 24) (.var 2))) (.var 1))) (.and (.eq (.var 3) (.add (.mul (.num 24) (.var 0)) (.var 1))) (.or (.and (.and (.le (.var 1) (.num 6)) (.not (.eq (.var 1) (.num 6)))) (.bit (.add (.slot 2) (.add (.mul (.add (.one) (.mul (.num 24) (.var 2))) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 7)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 6))) (.one))))) (.mul (.num 24) (.var 0)))) 1)) (.and (.le (.num 6) (.var 1)) (.bit (.add (.slot 2) (.add (.mul (.add (.one) (.mul (.num 24) (.add (.var 2) (.one)))) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 7)) (.num 2))) (.mul (.num 8) (.add (.add (.one) (.mul (.num 24) (.var 6))) (.one))))) (.mul (.num 24) (.var 0)))) 1))))))))))) (.or (.eq (.var 0) (.add (.slot 1) (.var 1))) (.or (.eq (.var 0) (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2)))) (.or (.eq (.var 0) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one)))) (.eq (.var 0) (.add (.add (.slot 1) (.add (.mul (.num 24) (.var 4)) (.num 2))) (.mul (.num 6) (.add (.add (.one) (.mul (.num 24) (.var 3))) (.one))))))))))))))) (.bit (.var 0) 1))))))

theorem fixedOne_rank_d1 (L : List Nat) :
    fixedOne L (fun e=>.var (e-1)) 1=fixedOne L (fun _=>.var 0) 0 := by
  induction L <;> simp_all [fixedOne,PaperI.NativeFormula.or,eq,numeral]

theorem nativeOnlyTemplate_exact (m : Nat) : evalBT m nativeOnlyTemplate=nativeOnlySpec m := by
  simp only [nativeOnlySpec,checkpointMod,nativeBitY,rowFlagY,stateFlagY,checkpoint,
    ATGPaperIIIModSyntax.nextRel,addr,total,stride,fieldsBase,inputWidth,timeBound,
    PaperI.NativeFormula.all,PaperI.NativeFormula.existsN,PaperI.NativeFormula.and,
    PaperI.NativeFormula.or,PaperI.NativeFormula.imp,PaperI.NativeFormula.iff,
    PaperI.NativeFormula.not,PaperI.NativeFormula.lt,PaperI.NativeFormula.eq,
    PaperI.NativeFormula.le,PaperI.NativeFormula.bit,PaperI.NativeFormula.succ,
    PaperI.NativeFormula.add,PaperI.NativeFormula.mul,PaperI.NativeFormula.zero,
    PaperI.NativeFormula.one,PaperI.NativeFormula.len,PaperI.NativeFormula.free,
    numeral,fixedOne_rank_d1,nativeOnlyTemplate,evalBT,evalNT]
  simp only [if_true,if_false,Nat.reduceAdd,Nat.reduceSub,fixedOne_rank_d1]
  rfl

theorem nativeOnlySpec_prim : Primrec (fun m=>godelBound (nativeOnlySpec m)) :=
  (evalBT_code_prim nativeOnlyTemplate).of_eq (fun m=>congrArg godelBound (nativeOnlyTemplate_exact m))

def swapStrEnv : SubCodes := (([],0),([1,0],0))
theorem numSub_swap : numSub swapStrEnv=NTerm.var := by
  funext i; simp [numSub,numCode,swapStrEnv,tailIndex,decodeTerm_godel]
theorem swap_string0 : strSub swapStrEnv 0=1 := rfl
theorem swap_string1 : strSub swapStrEnv 1=0 := rfl

#print axioms evalNT_code_prim
#print axioms evalBT_code_prim
#print axioms nativeOnlyTemplate_exact
#print axioms nativeOnlySpec_prim
end
end ATG.GuardedResourcePrograms
