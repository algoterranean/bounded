import GuardedVariableModulusCode
import GuardedExactScope

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIINativeScanFormula ATGPaperIIINativeOnly ATGPaperIIIModSyntax
noncomputable section

theorem natTerm_subString (ss : SSub) (n : Nat) :
    subTerm NTerm.var ss (natTerm n)=natTerm n := by
  induction n <;> simp_all [natTerm,subTerm]

theorem fixedOne_subString (ss : SSub) (L : List Nat) (i : Nat) :
    subBound NTerm.var ss (fixedOne L (fun _=>.var i) 0)=fixedOne L (fun _=>.var i) 0 := by
  induction L <;> simp_all [fixedOne,PaperI.NativeFormula.or,eq,numeral,subBound,subTerm,natTerm_subString]

theorem fixedOne_d1 (L : List Nat) :
    fixedOne L (fun e=>.var (e-1)) 1=fixedOne L (fun _=>.var 0) 0 := by
  induction L <;> simp_all [fixedOne,PaperI.NativeFormula.or,eq,numeral]

theorem nativeOnlySwap_exact (m : Nat) :
    subBound NTerm.var (strSub swapStrEnv) (nativeOnlySpec m)=
      subBound NTerm.var (fun i=>if i=0 then 1 else 0) (nativeOnlySpec m) := by
  simp only [nativeOnlySpec,checkpointMod,nativeBitY,rowFlagY,stateFlagY,checkpoint,
    ATGPaperIIIModSyntax.nextRel,addr,total,stride,fieldsBase,inputWidth,timeBound,
    PaperI.NativeFormula.all,PaperI.NativeFormula.existsN,PaperI.NativeFormula.and,
    PaperI.NativeFormula.or,PaperI.NativeFormula.imp,PaperI.NativeFormula.iff,
    PaperI.NativeFormula.not,PaperI.NativeFormula.lt,PaperI.NativeFormula.eq,
    PaperI.NativeFormula.le,PaperI.NativeFormula.bit,PaperI.NativeFormula.succ,
    PaperI.NativeFormula.add,PaperI.NativeFormula.mul,PaperI.NativeFormula.zero,
    PaperI.NativeFormula.one,PaperI.NativeFormula.len,PaperI.NativeFormula.free,
    numeral,subBound,subTerm,liftNN_var,natTerm_subString,swap_string0,swap_string1,
    if_pos,if_neg,Nat.one_ne_zero,fixedOne_d1,fixedOne_subString]
  simp only [Nat.zero_add,fixedOne_d1,fixedOne_subString]
  rfl

def variableNativeCode (m : Nat) : Nat := tag1 10 (tag1 0 (substBoundCode (swapStrEnv,godelBound (nativeOnlySpec m))))

theorem variableNativeCode_prim : Primrec variableNativeCode :=
  (tag1_prim 10).comp ((tag1_prim 0).comp (substBoundCode_prim.comp
    ((Primrec.const swapStrEnv).pair nativeOnlySpec_prim)))

theorem variableNativeCode_exact (m : Nat) : variableNativeCode m=godelFull (nativeOnly m) := by
  simp [variableNativeCode,nativeOnly,godelFull,substBoundCode,decodeBound_godel,numSub_swap,nativeOnlySwap_exact]

def variableGrantCode (v : (Nat×Nat)×Nat) : Nat :=
  tag2 5 (tag1 0 (godelBound (ATGPaperIIIPureBitLength.pureGuard ATGPaperIIICNExponent.cnExp v.1.1 v.1.2)))
    (variableNativeCode v.2)

theorem variableGrantCode_prim : Primrec variableGrantCode :=
  (tag2_prim 5).comp ((tag1_prim 0).comp (godelGuard_prim.comp Primrec.fst))
    (variableNativeCode_prim.comp Primrec.snd)

theorem variableGrantCode_exact (v : (Nat×Nat)×Nat) :
    variableGrantCode v=godelFull (guardedNativeGrant v.1.1 v.1.2 v.2) := by
  simp [variableGrantCode,variableNativeCode_exact,guardedNativeGrant,godelFull]

/-- Uniform, not only separately fixed-modulus, exact universal-close Gödel emitter. -/
def variableClosedCode (v : (Nat×Nat)×Nat) : Nat :=
  let g:=variableGrantCode v
  let d:=(fullData g).2
  closeCode 7 (closeCode 9 g d) d

theorem variableClosedCode_prim : Primrec variableClosedCode := by
  have hs := Primrec.snd.comp (fullData_prim.comp variableGrantCode_prim)
  exact (closeCode_prim 7).comp ((closeCode_prim 9).comp variableGrantCode_prim hs) hs

theorem variableClosedCode_exact (v : (Nat×Nat)×Nat) :
    variableClosedCode v=godelFull (universalClose (guardedNativeGrant v.1.1 v.1.2 v.2)) := by
  simp only [variableClosedCode,variableGrantCode_exact,fullData,decodeFull_godel,closeCodeS,closeCodeN,universalClose]

#print axioms nativeOnlySwap_exact
#print axioms variableNativeCode_prim
#print axioms variableClosedCode_prim
#print axioms variableClosedCode_exact
end
end ATG.GuardedResourcePrograms
