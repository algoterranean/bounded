import PaperIIPCMRawFrameExternal
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMRawFrameCertCopy
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good read_good)
open KeyMove (tab tab_get tab_set tab_same blank_tab)
open Comparator (symbol symbol_lt)
open Loader (trit)
open PCMCutoff (iter iter_add)
open PCMRawFrameExternal (dataTape data_good data_append)

def clearAt (cert:Word)(i j:Nat):Nat:=if j < i then 0 else symbol cert j
def clearTape (T:Nat)(cert:Word)(i:Nat):List Nat:=tab T (clearAt cert i)
theorem clear_good (T:Nat)(cert:Word)(i:Nat):Good (clearTape T cert i):=by
  intro a ha
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
  unfold clearAt
  split
  · decide
  · exact symbol_lt _ _

theorem clear_next (T:Nat)(cert:Word)(i:Nat)(hi:i≤T):
    (clearTape T cert i).set i 0=clearTape T cert (i+1):=by
  unfold clearTape
  rw [tab_set _ _ _ _ hi]
  apply congrArg (tab T)
  funext j
  by_cases h:j=i
  · subst j
    simp [clearAt]
  · rw [if_neg h]
    unfold clearAt
    by_cases hj : j < i
    · simp [hj,show j < i+1 by omega]
    · simp [hj,show ¬j < i+1 by omega]

theorem clear_done (T:Nat)(cert:Word):clearTape T cert cert.length=List.replicate (T+1) 0:=by
  unfold clearTape
  rw [←blank_tab]
  apply congrArg (tab T)
  funext j
  unfold clearAt
  split
  · rfl
  · rename_i hj
    simp [symbol,List.getElem?_eq_none (by omega:cert.length≤j)]

def spec : Spec where
  q:=1
  action:=fun _ _ w v x y z=>
    if v=0 then ⟨1,1,w,1,0,1,2,2,y,2,z,1⟩
    else ⟨0,1,w,2,0,2,v,2,y,2,z,1⟩
  pos:=by decide
  legal:=by
    intro s u w v x y z hs hu hw hv hx hy hz
    split <;> simp_all

/-- Copy the actual certificate from work tape 1 and clear it in the same
step. Work tape 0 head tracks certificate head without changing its
origin marker. Work tape 2 is shifted output; work tape 3 follows it. -/
def copyCfg (T s i:Nat)(cert out:Word)(A D E:List Nat):Config:=
  cfg s 0 i i (out.length+1) (out.length+1) 0 A (clearTape T cert i) (dataTape T out) D E

theorem read_cert (T:Nat)(cert:Word)(i:Nat)(hi:i≤T):
    (clearTape T cert i).getD i 0=symbol cert i:=by
  rw [clearTape,tab_get _ _ _ hi]
  simp [clearAt]
theorem copyBit (F cert out:Word)(T i:Nat)(A D E:List Nat)
    (gA:Good A)(gD:Good D)(gE:Good E)(hi:i<cert.length)(hTi:i≤T)(hT:out.length+1≤T):
    step .decision (some (code spec)) F (copyCfg T 0 i cert out A D E)=
      copyCfg T 0 (i+1) cert (out++[cert[i]]) A D E:=by
  have hv:(clearTape T cert i).getD i 0=trit cert[i]:=by
    rw [read_cert _ _ _ hTi]
    simp [symbol,List.getElem?_eq_getElem hi]
  have hn:trit cert[i]≠0:=by cases cert[i] <;> decide
  unfold copyCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
    (read_good _ _ gA) (read_good _ _ (clear_good _ _ _)) (read_good _ _ (data_good _ _)) (read_good _ _ gD) (read_good _ _ gE)]
  simp only [spec,hv,hn,if_false,moveInput,moveHead,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero]
  rw [PCMRight.set_same,PCMRight.set_same,PCMRight.set_same,clear_next _ _ _ hTi,data_append _ _ _ hT]
  rfl

theorem copyPrefix (F cert out:Word)(T i:Nat)(A D E:List Nat)
    (gA:Good A)(gD:Good D)(gE:Good E)(hi:i≤cert.length)(hTi:i≤T)(hT:out.length+i≤T):
    iter (step .decision (some (code spec)) F) (copyCfg T 0 0 cert out A D E) i=
      copyCfg T 0 i cert (out++cert.take i) A D E:=by
  induction i with
  | zero=>simp [iter]
  | succ i ih=>
    rw [iter,ih (by omega) (by omega) (by omega),
      copyBit _ _ _ _ _ _ _ _ gA gD gE (by omega) (by omega) (by simp [List.length_take];omega)]
    rw [List.take_succ_eq_append_getElem (show i<cert.length by omega)]
    simp [List.append_assoc]

theorem copyEnd (F cert out:Word)(T:Nat)(A D E:List Nat)
    (gA:Good A)(gD:Good D)(gE:Good E)(hTi:cert.length≤T)(hT:out.length+1≤T):
    step .decision (some (code spec)) F (copyCfg T 0 cert.length cert out A D E)=
      copyCfg T 1 cert.length cert (out++[true]) A D E:=by
  have hv:(clearTape T cert cert.length).getD cert.length 0=0:=by
    rw [read_cert _ _ _ hTi]
    simp [symbol]
  unfold copyCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
    (read_good _ _ gA) (read_good _ _ (clear_good _ _ _)) (read_good _ _ (data_good _ _)) (read_good _ _ gD) (read_good _ _ gE)]
  simp only [spec,hv,if_true,moveInput,moveHead,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero]
  have hB: (clearTape T cert cert.length).set cert.length 0=clearTape T cert cert.length:=by
    simpa only [hv] using PCMRight.set_same (clearTape T cert cert.length) cert.length
  have hW:=data_append T out true hT
  change (dataTape T out).set (out.length+1) 2=_ at hW
  rw [PCMRight.set_same,PCMRight.set_same,PCMRight.set_same,hB,hW]
  rfl

theorem copyAll (F cert out:Word)(T:Nat)(A D E:List Nat)
    (gA:Good A)(gD:Good D)(gE:Good E)(hT:out.length+cert.length+1≤T):
    iter (step .decision (some (code spec)) F) (copyCfg T 0 0 cert out A D E) (cert.length+1)=
      copyCfg T spec.q cert.length cert (out++mark cert) A D E:=by
  rw [iter,copyPrefix _ _ _ _ _ _ _ _ gA gD gE (by omega) (by omega) (by omega),List.take_length,
    copyEnd _ _ _ _ _ _ _ gA gD gE (by omega) (by simp;omega)]
  simp [spec,mark,List.append_assoc]

#print axioms clear_next
#print axioms clear_done
#print axioms copyBit
#print axioms copyAll
end ATG.PaperII.PCMRawFrameCertCopy
