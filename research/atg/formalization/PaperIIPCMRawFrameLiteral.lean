import PaperIIPCMRawFrameExternal
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMRawFrameLiteral
open PaperI.Native PCMDecisionFull PCMRawFrameExternal
open Loader (trit)
open PCMClockSplice (Good read_good zeroTape)
open PCMCutoff (iter)
open KeyMove (tab tab_get tab_set blank_tab)
open Comparator (symbol)

def spec (w:Word):Spec where
  q:=w.length+1
  action:=fun s _ a b c d e=>
    if s<w.length then ⟨s+1,1,a,1,b,1,trit (w.getD s false),2,d,2,e,1⟩
    else ⟨w.length+1,1,a,1,b,1,c,1,d,1,e,1⟩
  pos:=by simp
  legal:=by
    intro s u a b c d e hs hu ha hb hc hd he
    have ht:trit (w.getD s false)<3:=by cases w.getD s false<;>decide
    by_cases h:s<w.length
    · have ht':trit w[s]<3:=by cases w[s]<;>decide
      simp [h,ha,hb,hc,hd,he,ht']
      omega
    · simp [h,ha,hb,hc,hd,he]

theorem bit (w F out:Word)(T i:Nat)(A B D E:List Nat)
    (gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)(hi:i<w.length)(hT:out.length+1≤T):
    step .decision (some (code (spec w))) F (dataCfg T i 0 out A B D E)=
      dataCfg T (i+1) 0 (out++[w[i]]) A B D E:=by
  unfold dataCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by change i<w.length+1;omega)
    (read_good _ _ gA) (read_good _ _ gB) (read_good _ _ (data_good _ _)) (read_good _ _ gD) (read_good _ _ gE)]
  simp [spec,hi,moveHead,moveInput,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rw [data_append _ _ _ hT]
  try rfl

theorem emitPrefix (w F out:Word)(T i:Nat)(A B D E:List Nat)
    (gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)(hi:i≤w.length)(hT:out.length+i≤T):
    iter (step .decision (some (code (spec w))) F) (dataCfg T 0 0 out A B D E) i=
      dataCfg T i 0 (out++w.take i) A B D E:=by
  induction i with
  | zero=>simp [iter]
  | succ i ih=>
    rw [iter,ih (by omega) (by omega),bit _ _ _ _ _ _ _ _ _ gA gB gD gE (by omega) (by simp [List.length_take];omega)]
    rw [List.take_succ_eq_append_getElem (show i<w.length by omega)]
    simp [List.append_assoc]

theorem finish (w F out:Word)(T:Nat)(A B D E:List Nat)
    (gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E):
    step .decision (some (code (spec w))) F (dataCfg T w.length 0 out A B D E)=
      dataCfg T (spec w).q 0 out A B D E:=by
  unfold dataCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by change w.length<w.length+1;omega)
    (read_good _ _ gA) (read_good _ _ gB) (read_good _ _ (data_good _ _)) (read_good _ _ gD) (read_good _ _ gE)]
  simp [spec,moveHead,moveInput]

theorem full (w F out:Word)(T:Nat)(A B D E:List Nat)
    (gA:Good A)(gB:Good B)(gD:Good D)(gE:Good E)(hT:out.length+w.length≤T):
    iter (step .decision (some (code (spec w))) F) (dataCfg T 0 0 out A B D E) (w.length+1)=
      dataCfg T (spec w).q 0 (out++w) A B D E:=by
  rw [iter,emitPrefix _ _ _ _ _ _ _ _ _ gA gB gD gE (by omega) hT,List.take_length]
  exact finish _ _ _ _ _ _ _ _ gA gB gD gE

theorem dataTape_eq_inputTape (w:Word)(T:Nat)(hw:w.length≤T):
    dataTape T w=SourceVirtualInput.inputTape T w:=by
  have hl1:(dataTape T w).length=T+1:=KeyMove.tab_length _ _
  have hl2:(SourceVirtualInput.inputTape T w).length=T+1:=SourceVirtualInput.input_length _ _ hw
  apply List.ext_getElem
  · rw [hl1,hl2]
  · intro i hi hj
    have hv:(dataTape T w).getD i 0=dataAt w i:=tab_get _ _ _ (by omega)
    have hI:(SourceVirtualInput.inputTape T w).getD i 0=dataAt w i:=by
      cases i with
      | zero=>rfl
      | succ j=>
        have he:(fun b=>trit b)=PCMSearchBuffer.digit:=by funext b;cases b<;>rfl
        simp only [SourceVirtualInput.inputTape,dataAt,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
          Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
        by_cases h:j<w.length
        · rw [List.getElem?_append_left (by simpa using h)]
          simp [Comparator.symbol,List.getElem?_eq_getElem h,he]
        · have hn:w.length≤j:=by omega
          rw [List.getElem?_append_right (by simpa using hn)]
          simp [Comparator.symbol,List.getElem?_eq_none hn,List.getElem?_replicate]
          split <;> rfl
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hv
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] at hI
    exact hv.trans hI.symm

#print axioms full
#print axioms dataTape_eq_inputTape
end ATG.PaperII.PCMRawFrameLiteral
