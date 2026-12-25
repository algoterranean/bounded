import PaperIIControllerWordOps
import PaperIIControllerNormalizeActions1066

/-! The real normalized search table has 972 rows for each state.
All row addresses, virtual source head/state and actual work-scan
trits are obtained with genuine bounded native unary arithmetic. -/
set_option maxHeartbeats 600000
namespace ATG.PaperII.ControllerNormalizeAddress1067
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMWordCompFull PCMRecordHeadStep PCMTraceDims ConePack Loader
open ControllerWordOps ControllerUnaryDivision
open CanonicalClockNative (U)

def ctx (C:Code)(x:Word):Word:=encode [markedCode .search C,x]
def input (C:Code)(x:Word)(i:Nat):Word:=pairRaw (U i) (ctx C x)
def rawCode (w:Word):Word:=nth 0 (right w)
def data (w:Word):Word:=nth 1 (right w)
theorem rawCode_rep:WRep rawCode:=wordComp (nth 0) right (nth_rep 0) PCMRight.right_rep
theorem data_rep:WRep data:=wordComp (nth 1) right (nth_rep 1) PCMRight.right_rep
def oldQ (w:Word):Word:=PCMCodeShape.qWord (rawCode w)
theorem oldQ_rep:WRep oldQ:=wordComp PCMCodeShape.qWord rawCode PCMCodeShape.qWord_rep rawCode_rep
def W :WF:=plus (unaryOf data) (num 2)
theorem W_rep:WRep W:=plus_rep _ _ (unaryOf_rep _ data_rep) (num_rep 2)
def base :WF:=plus (num 1) (times oldQ W)
theorem base_rep:WRep base:=plus_rep _ _ (num_rep _) (times_rep _ _ oldQ_rep W_rep)
def newQ :WF:=plus base (num 5)
theorem newQ_rep:WRep newQ:=plus_rep _ _ base_rep (num_rep _)
def phase :WF:=div 972 left
theorem phase_rep:WRep phase:=div_rep _ _ PCMLeft.left_rep
def off :WF:=mod 243 left
theorem off_rep:WRep off:=mod_rep _ _ PCMLeft.left_rep
def phasePred:WF:=dec phase
theorem phasePred_rep:WRep phasePred:=dec_rep _ phase_rep
def virtualArg (w:Word):Word:=pairRaw (phasePred w) (W w)
theorem virtualArg_rep:WRep virtualArg:=PCMPairFull.pair _ _ phasePred_rep W_rep
def virtState (w:Word):Word:=quotient (virtualArg w)
theorem virtState_rep:WRep virtState:=wordComp quotient virtualArg quotient_rep virtualArg_rep
def virtHead (w:Word):Word:=remainder (virtualArg w)
theorem virtHead_rep:WRep virtHead:=wordComp remainder virtualArg remainder_rep virtualArg_rep
def rOut :WF:=div 27 (mod 81 off)
def r0 :WF:=div 9 (mod 27 off)
def r1 :WF:=div 3 (mod 9 off)
def rTimer :WF:=mod 3 off
theorem rOut_rep:WRep rOut:=div_rep _ _ (mod_rep _ _ off_rep)
theorem r0_rep:WRep r0:=div_rep _ _ (mod_rep _ _ off_rep)
theorem r1_rep:WRep r1:=div_rep _ _ (mod_rep _ _ off_rep)
theorem rTimer_rep:WRep rTimer:=mod_rep _ _ off_rep
def setupTest (w:Word):Bool:=eq phase (num 0) w
theorem setupTest_rep:BRep setupTest:=eq_rep _ _ phase_rep (num_rep _)
def liveTest (w:Word):Bool:=lt phase base w
theorem liveTest_rep:BRep liveTest:=lt_rep _ _ phase_rep base_rep

theorem rawCode_exact (C:Code)(x:Word)(i:Nat):rawCode (input C x i)=markedCode .search C:=by
  rw [rawCode,input,right_pair]
  exact nth_encode _ _ (by simp)
theorem data_exact (C:Code)(x:Word)(i:Nat):data (input C x i)=x:=by
  rw [data,input,right_pair]
  exact nth_encode _ _ (by simp)
theorem oldQ_exact (C:Code)(x:Word)(i:Nat)(hc:Legal .search C):oldQ (input C x i)=U C.q:=by
  rw [oldQ,rawCode_exact,qSearch_exact C hc]
theorem W_exact (C:Code)(x:Word)(i:Nat):W (input C x i)=U (NormalizedSearch.W x):=by
  apply plus_U _ _
  · rw [unaryOf,data_exact];rfl
  · rfl
theorem base_exact (C:Code)(x:Word)(i:Nat)(hc:Legal .search C):
    base (input C x i)=U (NormalizedSearch.base C x):=by
  unfold base
  apply plus_U _ _
  · rfl
  · rw [times_U,oldQ_exact _ _ _ hc,W_exact]
    simp [U]
theorem newQ_exact (C:Code)(x:Word)(i:Nat)(hc:Legal .search C):
    newQ (input C x i)=U (NormalizedSearch.q C x):=
  plus_U _ _ _ _ _ (base_exact C x i hc) rfl
theorem phase_exact (C:Code)(x:Word)(i:Nat):phase (input C x i)=U (i/972):=by
  rw [phase,div,input,left_pair,divConst_exact _ _ (by decide)]
  simp [U]
theorem off_exact (C:Code)(x:Word)(i:Nat):off (input C x i)=U (i%243):=by
  rw [off,mod,input,left_pair,modConst_exact _ _ (by decide)]
  simp [U]
theorem pred_exact (C:Code)(x:Word)(i:Nat):phasePred (input C x i)=U (i/972-1):=by
  rw [phasePred,dec,phase_exact]
  simp [U,predWord_unary]
theorem virtState_exact (C:Code)(x:Word)(i:Nat):
    virtState (input C x i)=U ((i/972-1)/NormalizedSearch.W x):=by
  rw [virtState,virtualArg,pred_exact,W_exact,quotient_exact _ _ (NormalizedSearch.W_pos x)]
theorem virtHead_exact (C:Code)(x:Word)(i:Nat):
    virtHead (input C x i)=U ((i/972-1)%NormalizedSearch.W x):=by
  rw [virtHead,virtualArg,pred_exact,W_exact,remainder_exact _ _ (NormalizedSearch.W_pos x)]

theorem rOut_exact (C:Code)(x:Word)(i:Nat):rOut (input C x i)=U ((i%243)%81/27):=by
  rw [rOut,div,mod,off_exact,modConst_exact _ _ (by decide),divConst_exact _ _ (by decide)]
  simp [U]
theorem r0_exact (C:Code)(x:Word)(i:Nat):r0 (input C x i)=U ((i%243)%27/9):=by
  rw [r0,div,mod,off_exact,modConst_exact _ _ (by decide),divConst_exact _ _ (by decide)]
  simp [U]
theorem r1_exact (C:Code)(x:Word)(i:Nat):r1 (input C x i)=U ((i%243)%9/3):=by
  rw [r1,div,mod,off_exact,modConst_exact _ _ (by decide),divConst_exact _ _ (by decide)]
  simp [U]
theorem rTimer_exact (C:Code)(x:Word)(i:Nat):rTimer (input C x i)=U ((i%243)%3):=by
  rw [rTimer,mod,off_exact,modConst_exact _ _ (by decide)]
  simp [U]
theorem setupTest_exact (C:Code)(x:Word)(i:Nat):
    setupTest (input C x i)=true↔i/972=0:=by
  rw [setupTest,eq,PCMRecordHeadStep.eqW_exact,phase_exact,num]
  simp [U]
theorem liveTest_exact (C:Code)(x:Word)(i:Nat)(hc:Legal .search C):
    liveTest (input C x i)=true↔i/972<NormalizedSearch.base C x:=by
  rw [liveTest,lt,PCMNativeUnpair1065.less_exact,phase_exact,base_exact _ _ _ hc]
  simp [U]

def sourceArgs :WF:=packFields [rawCode,data,virtState,virtHead,off]
theorem sourceArgs_rep:WRep sourceArgs:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact rawCode_rep
  · exact data_rep
  · exact virtState_rep
  · exact virtHead_rep
  · exact off_rep
def cleanupArgs :WF:=packFields [base,phase,rOut,r0,r1,rTimer]
theorem cleanupArgs_rep:WRep cleanupArgs:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact base_rep
  · exact phase_rep
  · exact rOut_rep
  · exact r0_rep
  · exact r1_rep
  · exact rTimer_rep

theorem sourceArgs_exact (C:Code)(x:Word)(i:Nat):
    sourceArgs (input C x i)=encode [markedCode .search C,x,
      U ((i/972-1)/NormalizedSearch.W x),U ((i/972-1)%NormalizedSearch.W x),U (i%243)]:=by
  simp only [sourceArgs,packFields,List.map_cons,List.map_nil,rawCode_exact,data_exact,virtState_exact,virtHead_exact,off_exact]
theorem cleanupArgs_exact (C:Code)(x:Word)(i:Nat)(hc:Legal .search C):
    cleanupArgs (input C x i)=encode [U (NormalizedSearch.base C x),U (i/972),
      U ((i%243)%81/27),U ((i%243)%27/9),U ((i%243)%9/3),U ((i%243)%3)]:=by
  simp only [cleanupArgs,packFields,List.map_cons,List.map_nil,base_exact _ _ _ hc,phase_exact,
    rOut_exact,r0_exact,r1_exact,rTimer_exact]

theorem live_bounds (C:Code)(x:Word)(i:Nat)(h0 : 0 < i / 972)
    (hl : i / 972 < NormalizedSearch.base C x):
    (i / 972 - 1) / NormalizedSearch.W x < C.q ∧ (i / 972 - 1) % NormalizedSearch.W x ≤ x.length+1:=by
  have hp:0<NormalizedSearch.W x:=NormalizedSearch.W_pos x
  constructor
  · apply (Nat.div_lt_iff_lt_mul hp).mpr
    unfold NormalizedSearch.base at hl
    omega
  · have hh:=Nat.mod_lt (i/972-1) hp
    unfold NormalizedSearch.W at hh ⊢
    omega

theorem live_source_legal (C:Code)(x:Word)(s h off:Nat)(hc:Legal .search C)
    (hs:s<C.q) (hoff:off<9):rowOK .search C.q (NormalizedSearch.sourceRow C x s h off)=true:=by
  let j:=s*36+inputSymbol x h*9+off
  have hs':s*36+36≤C.q*36:=by
    have he:=Nat.mul_le_mul_right 36 (show s+1≤C.q by omega)
    rw [Nat.add_mul,Nat.one_mul] at he
    exact he
  have hb:=inputSymbol_bound x h
  have hL:C.rows.length=C.q*36:=by simpa [scans,tapes] using hc.2.1
  have hj:j<C.rows.length:=by rw [hL];dsimp [j];omega
  unfold NormalizedSearch.sourceRow
  change rowOK .search C.q (C.rows.getD j (defaultRow C.q))=true
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  exact hc.2.2 _ (List.getElem_mem hj)

#print axioms oldQ_rep
#print axioms W_rep
#print axioms newQ_rep
#print axioms phase_rep
#print axioms virtState_rep
#print axioms virtHead_rep
#print axioms setupTest_rep
#print axioms liveTest_rep
#print axioms oldQ_exact
#print axioms base_exact
#print axioms newQ_exact
#print axioms phase_exact
#print axioms off_exact
#print axioms virtState_exact
#print axioms virtHead_exact
#print axioms setupTest_exact
#print axioms liveTest_exact
#print axioms sourceArgs_rep
#print axioms cleanupArgs_rep
#print axioms sourceArgs_exact
#print axioms cleanupArgs_exact
#print axioms live_bounds
#print axioms live_source_legal
end ATG.PaperII.ControllerNormalizeAddress1067
