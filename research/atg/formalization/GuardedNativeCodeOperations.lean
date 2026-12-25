import GuardedFormulaSubstitution
import GuardedProofRowCode

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def weakeningNEnv : SubCodes := (([],1),([],0))
def weakeningSEnv : SubCodes := (([],0),([],1))
def instNEnv (a : Nat) : SubCodes := (([a],0),([],0))
def instSEnv (i : Nat) : SubCodes := (([],0),([i],0))

theorem numSub_weakN : numSub weakeningNEnv=fun i=>.var (i+1) := by
  funext i; simp [numSub,numCode,weakeningNEnv,tailIndex,decodeTerm_godel]
theorem strSub_weakN : strSub weakeningNEnv=id := by
  funext i; simp [strSub,strCode,weakeningNEnv,tailIndex,id]
theorem numSub_weakS : numSub weakeningSEnv=NTerm.var := by
  funext i; simp [numSub,numCode,weakeningSEnv,tailIndex,decodeTerm_godel]
theorem strSub_weakS : strSub weakeningSEnv=Nat.succ := by
  funext i; simp [strSub,strCode,weakeningSEnv,tailIndex]
theorem numSub_instN (a : Nat) : numSub (instNEnv a)=push (decodeTerm a) NTerm.var := by
  funext i;cases i <;> simp [numSub,numCode,instNEnv,tailIndex,push,decodeTerm_godel]
theorem strSub_instN (a : Nat) : strSub (instNEnv a)=id := by
  funext i;simp [strSub,strCode,instNEnv,tailIndex,id]
theorem numSub_instS (i : Nat) : numSub (instSEnv i)=NTerm.var := by
  funext j;simp [numSub,numCode,instSEnv,tailIndex,decodeTerm_godel]
theorem strSub_instS (i : Nat) : strSub (instSEnv i)=push i id := by
  funext j;cases j <;> simp [strSub,strCode,instSEnv,tailIndex,push,id]

def weakNCode (p : Nat) := substFullCode (weakeningNEnv,p)
def weakSCode (p : Nat) := substFullCode (weakeningSEnv,p)
def instNCode (p a : Nat) := substFullCode (instNEnv a,p)
def instSCode (p i : Nat) := substFullCode (instSEnv i,p)

theorem weakNCode_prim : Primrec weakNCode :=
  substFullCode_prim.comp ((Primrec.const weakeningNEnv).pair Primrec.id)
theorem weakSCode_prim : Primrec weakSCode :=
  substFullCode_prim.comp ((Primrec.const weakeningSEnv).pair Primrec.id)
theorem instNEnv_prim : Primrec instNEnv :=
  ((Primrec.list_cons.comp Primrec.id (Primrec.const [])).pair (Primrec.const 0)).pair (Primrec.const ([],0))
theorem instSEnv_prim : Primrec instSEnv :=
  (Primrec.const ([],0)).pair ((Primrec.list_cons.comp Primrec.id (Primrec.const [])).pair (Primrec.const 0))
theorem instNCode_prim : Primrec₂ instNCode :=
  substFullCode_prim.comp ((instNEnv_prim.comp Primrec.snd).pair Primrec.fst)
theorem instSCode_prim : Primrec₂ instSCode :=
  substFullCode_prim.comp ((instSEnv_prim.comp Primrec.snd).pair Primrec.fst)

theorem weakNCode_exact (p : Nat) : weakNCode p=godelFull (weakN (decodeFull p)) := by
  simp [weakNCode,substFullCode,weakN,numSub_weakN,strSub_weakN]
theorem weakSCode_exact (p : Nat) : weakSCode p=godelFull (weakS (decodeFull p)) := by
  simp [weakSCode,substFullCode,weakS,numSub_weakS,strSub_weakS]
theorem instNCode_exact (p a : Nat) : instNCode p a=godelFull (instN (decodeFull p) (decodeTerm a)) := by
  simp [instNCode,substFullCode,instN,numSub_instN,strSub_instN]
theorem instSCode_exact (p i : Nat) : instSCode p i=godelFull (instS (decodeFull p) i) := by
  simp [instSCode,substFullCode,instS,numSub_instS,strSub_instS]

def canonFullCode (n : Nat) : Nat := (fullData n).1
def canonTermCode (n : Nat) : Nat := termShiftCode (0,0) n
def canonBoundCode (n : Nat) : Nat := (boundData 0 n).1

theorem canonFullCode_prim : Primrec canonFullCode := Primrec.fst.comp fullData_prim
theorem canonTermCode_prim : Primrec canonTermCode := termShiftCode_prim.comp (Primrec.const (0,0)) Primrec.id
theorem canonBoundCode_prim : Primrec canonBoundCode :=
  Primrec.fst.comp (boundData_prim.comp (Primrec.const 0) Primrec.id)

theorem canonFullCode_exact (n : Nat) : canonFullCode n=godelFull (decodeFull n) := rfl
theorem canonTermCode_exact (n : Nat) : canonTermCode n=godelTerm (decodeTerm n) := by
  simp only [canonTermCode,termShiftCode,termData]
  rw [renameTerm_identity]
theorem canonBoundCode_exact (n : Nat) : canonBoundCode n=godelBound (decodeBound n) := by
  simp [canonBoundCode,boundData,shiftedBound_zero]

def canonContext (n : Nat) : List Nat := (Denumerable.ofNat (List Nat) n).map canonFullCode
theorem canonContext_prim : Primrec canonContext :=
  Primrec.list_map (Primrec.ofNat (List Nat)) (canonFullCode_prim.comp Primrec.snd).to₂
theorem canonContext_exact (n : Nat) : canonContext n=(decodeContext n).map godelFull := by
  simp [canonContext,decodeContext,List.map_map,Function.comp_def,canonFullCode_exact]
def weakNCtx (n : Nat) : List Nat := (Denumerable.ofNat (List Nat) n).map weakNCode
def weakSCtx (n : Nat) : List Nat := (Denumerable.ofNat (List Nat) n).map weakSCode
theorem weakNCtx_prim : Primrec weakNCtx :=
  Primrec.list_map (Primrec.ofNat (List Nat)) (weakNCode_prim.comp Primrec.snd).to₂
theorem weakSCtx_prim : Primrec weakSCtx :=
  Primrec.list_map (Primrec.ofNat (List Nat)) (weakSCode_prim.comp Primrec.snd).to₂
theorem weakNCtx_exact (n : Nat) : weakNCtx n=((decodeContext n).map weakN).map godelFull := by
  simp [weakNCtx,decodeContext,List.map_map,Function.comp_def,weakNCode_exact]
theorem weakSCtx_exact (n : Nat) : weakSCtx n=((decodeContext n).map weakS).map godelFull := by
  simp [weakSCtx,decodeContext,List.map_map,Function.comp_def,weakSCode_exact]

#print axioms weakNCode_prim
#print axioms instNCode_prim
#print axioms weakNCtx_exact
#print axioms weakSCtx_exact
end
end ATG.GuardedResourcePrograms
