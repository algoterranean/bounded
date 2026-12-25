import PaperIIControllerStripDispatch
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerStripNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps ControllerUnaryDivision
open CanonicalClockNative (U)
open ConePack Loader PCMRecordHeadStep PCMRecordTransition
open SourceOutputTransform SourceMarkerClosure
noncomputable section

def value (a:Nat):WF:=fun _=>beBits 2 a
theorem value_rep (a:Nat):WRep (value a):=ProducerBasic.const_rep _
def outVal:WF:=sel (eq (act 5) (value 1)) (num 1)
  (sel (eq (act 5) (value 2)) (num 2) (num 0))
theorem outVal_rep:WRep outVal:=sel_rep _ _ _ (eq_rep _ _ (act_rep _) (value_rep _)) (num_rep _)
  (sel_rep _ _ _ (eq_rep _ _ (act_rep _) (value_rep _)) (num_rep _) (num_rep _))
def noOut:Word→Bool:=eq outVal (num 0)
theorem noOut_rep:BRep noOut:=eq_rep _ _ outVal_rep (num_rep _)
def nextFilt:WF:=sel noOut filt outVal
theorem nextFilt_rep:WRep nextFilt:=sel_rep _ _ _ noOut_rep filt_rep outVal_rep
def emitVal:WF:=sel noOut (num 0) filt
theorem emitVal_rep:WRep emitVal:=sel_rep _ _ _ noOut_rep (num_rep _) filt_rep
def nextDest:WF:=plus (times (minU oldDest q) (num 3)) nextFilt
theorem nextDest_rep:WRep nextDest:=plus_rep _ _
  (times_rep _ _ (minU_rep _ _ oldDest_rep q_rep) (num_rep _)) nextFilt_rep
def dst:WF:=binary nextDest (widthOf Q)
theorem dst_rep:WRep dst:=binary_rep _ _ nextDest_rep (widthOf_rep _ Q_rep)
def outputBits:WF:=binary emitVal (num 2)
theorem outputBits_rep:WRep outputBits:=binary_rep _ _ emitVal_rep (num_rep 2)

def flattenFields (fs:List WF):WF:=fun w=>PCMFlattenFull.flatten (packFields fs w)
theorem flattenFields_rep (fs:List WF)(h:∀ f∈fs,WRep f):WRep (flattenFields fs):=
  wordComp PCMFlattenFull.flatten (packFields fs) PCMFlattenFull.flatten_rep (packFields_rep _ h)
theorem flattenFields_exact (fs:List WF)(w:Word):
    flattenFields fs w=(fs.map fun f=>f w).flatten:=by
  unfold flattenFields packFields
  rw [PCMFlattenFull.flatten_encoded]

def liveBits:WF:=flattenFields [dst,act 0,act 1,act 2,act 3,act 4,outputBits]
theorem liveBits_rep:WRep liveBits:=by
  apply flattenFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact dst_rep
  exact act_rep 0
  exact act_rep 1
  exact act_rep 2
  exact act_rep 3
  exact act_rep 4
  exact outputBits_rep

def flushDest:WF:=binary Q (widthOf Q)
theorem flushDest_rep:WRep flushDest:=binary_rep _ _ Q_rep (widthOf_rep _ Q_rep)
def flushW:WF:=binary (div 3 (mod 9 off)) (num 2)
theorem flushW_rep:WRep flushW:=binary_rep _ _ (div_rep _ _ (mod_rep _ _ off_rep)) (num_rep 2)
def flushV:WF:=binary (mod 3 off) (num 2)
theorem flushV_rep:WRep flushV:=binary_rep _ _ (mod_rep _ _ off_rep) (num_rep 2)
def flushBits:WF:=flattenFields [flushDest,flushW,flushV,value 1,value 1,value 1,value 0]
theorem flushBits_rep:WRep flushBits:=by
  apply flattenFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact flushDest_rep
  exact flushW_rep
  exact flushV_rep
  all_goals exact value_rep _
def emitRow:WF:=sel live liveBits flushBits
theorem emitRow_rep:WRep emitRow:=sel_rep _ _ _ live_rep liveBits_rep flushBits_rep

theorem outVal_exact (C:Code)(j:Nat)(hc:Legal .search C)(hs:j/36/3<C.q):
    outVal (input C j)=U ((sourceRow C j).actions.getD 5 0):=by
  let w:=input C j
  let a:=(sourceRow C j).actions.getD 5 0
  have ha:a<3:=act_bound _ _ _ (hc.2.2 _ (sourceRow_mem _ _ hc hs)) 5
  have hAct:act 5 w=beBits 2 a:=act_exact C j 5 hc hs (by decide)
  have ha':a=0∨a=1∨a=2:=by omega
  change outVal w=U a
  rcases ha' with ha0|ha1|ha2
  · simp [outVal,sel,eq,eqW,eqPair,left_pair,right_pair,hAct,ha0,value,num] <;> decide
  · simp [outVal,sel,eq,eqW,eqPair,left_pair,right_pair,hAct,ha1,value,num] <;> decide
  · simp [outVal,sel,eq,eqW,eqPair,left_pair,right_pair,hAct,ha2,value,num] <;> decide

theorem filter_exact (C:Code)(j:Nat)(hc:Legal .search C)(hs:j/36/3<C.q):
    nextFilt (input C j)=U (stripFilter.next (j/36%3) ((sourceRow C j).actions.getD 5 0)) ∧
    emitVal (input C j)=U (stripFilter.emit (j/36%3) ((sourceRow C j).actions.getD 5 0)):=by
  let w:=input C j
  let a:=(sourceRow C j).actions.getD 5 0
  have hf:filt w=U (j/36%3):=(dispatch_exact C j hc).2.1
  have ho:outVal w=U a:=outVal_exact C j hc hs
  have hN:noOut w=decide (a=0):=by
    unfold noOut eq eqW eqPair
    rw [left_pair,right_pair,ho]
    exact CanonicalClockNative.unary_eq _ _
  change nextFilt w=U (stripFilter.next (j/36%3) a) ∧ emitVal w=U (stripFilter.emit (j/36%3) a)
  by_cases h:a=0 <;> simp [nextFilt,emitVal,sel,hN,h,hf,ho,stripFilter,num]

theorem liveBits_exact (C:Code)(j:Nat)(hc:Legal .search C)(hs:j/36/3<C.q):
    liveBits (input C j)=rowBits .search (SourceOutputTransform.q stripFilter C)
      (mapRow stripFilter C (j/36%3) (sourceRow C j)):=by
  let w:=input C j
  let R:=sourceRow C j
  let p:=j/36%3
  let A:=stripFilter.next p (R.actions.getD 5 0)
  let V:=stripFilter.emit p (R.actions.getD 5 0)
  have hR:rowOK .search C.q R=true:=hc.2.2 _ (sourceRow_mem _ _ hc hs)
  have hlen:R.actions.length=6:=(rowOK_iff _ _ _).mp hR |>.2.1
  have ha:R.actions.getD 5 0<3:=act_bound _ _ _ hR 5
  have hp:p<3:=by dsimp [p];omega
  have hA:A<3:=stripFilter.next_lt p _ hp ha
  have hV:V<3:=stripFilter.emit_lt p _ hp ha
  have hQ:Q w=U ((C.q+1)*3):=(dispatch_exact C j hc).2.2.2.2
  have hq:q w=U C.q:=(dispatch_exact C j hc).2.2.2.1
  have hd:oldDest w=U R.dest:=oldDest_exact C j hc hs
  have hN:nextFilt w=U A:=(filter_exact C j hc hs).1
  have hE:emitVal w=U V:=(filter_exact C j hc hs).2
  have hT:times (minU oldDest q) (num 3) w=U (min R.dest C.q*3):=by
    rw [times_U,minU_exact _ _ _ _ _ hd hq];simp [num,U]
  have hn:nextDest w=U (min R.dest C.q*3+A):=plus_U _ _ _ _ _ hT hN
  have hW:(widthOf Q w).length=width ((C.q+1)*3):=by rw [widthOf_len,hQ];simp [U]
  have hNbound:(nextDest w).length<2^(widthOf Q w).length:=by
    rw [hn,hW]
    simp only [U,List.length_replicate]
    have hmin:=Nat.min_le_right R.dest C.q
    exact (show min R.dest C.q*3+A≤(C.q+1)*3+1 by omega).trans_lt (width_bound _)
  have hD:dst w=beBits (width ((C.q+1)*3)) (min R.dest C.q*3+A):=by
    rw [dst,binary_exact _ _ _ hNbound,hW,hn];simp [U]
  have hOut:outputBits w=beBits 2 V:=by
    rw [outputBits,binary_exact _ _ _ (by rw [hE];simp [num,U];omega),hE]
    simp [num,U]
  have hAct (i:Nat)(hi:i<6):act i w=beBits 2 (R.actions.getD i 0):=act_exact C j i hc hs hi
  have hDef (i:Nat)(hi:i<6):R.actions.getD i 0=R.actions.getD i 1:=act_getD _ _ _ _ (by omega)
  change liveBits w=_
  rw [liveBits,flattenFields_exact]
  simp only [List.map_cons,List.map_nil,hD,hOut,hAct 0 (by decide),hAct 1 (by decide),
    hAct 2 (by decide),hAct 3 (by decide),hAct 4 (by decide)]
  rw [hDef 2 (by decide),hDef 3 (by decide),hDef 4 (by decide)]
  rfl

theorem flushBits_exact (C:Code)(j:Nat)(hc:Legal .search C):
    flushBits (input C j)=rowBits .search (SourceOutputTransform.q stripFilter C)
      (flushRow stripFilter C (j/36%3) (j%36)):=by
  let w:=input C j
  have hQ:Q w=U ((C.q+1)*3):=(dispatch_exact C j hc).2.2.2.2
  have hO:off w=U (j%36):=(dispatch_exact C j hc).2.2.1
  have hW:(widthOf Q w).length=width ((C.q+1)*3):=by rw [widthOf_len,hQ];simp [U]
  have hD:flushDest w=beBits (width ((C.q+1)*3)) ((C.q+1)*3):=by
    rw [flushDest,binary_exact _ _ _ (by rw [hQ,hW];simp only [U,List.length_replicate];have:=width_bound ((C.q+1)*3);omega),hW,hQ]
    simp [U]
  have hM:mod 9 off w=U ((j%36)%9):=by rw [mod,hO,modConst_exact _ _ (by decide)];simp [U]
  have h1:div 3 (mod 9 off) w=U ((j%36)%9/3):=by rw [div,hM,divConst_exact _ _ (by decide)];simp [U]
  have h2:mod 3 off w=U ((j%36)%3):=by rw [mod,hO,modConst_exact _ _ (by decide)];simp [U]
  have hF1:flushW w=beBits 2 ((j%36)%9/3):=by rw [flushW,binary_exact _ _ _ (by rw [h1];simp [num,U];omega),h1];simp [num,U]
  have hF2:flushV w=beBits 2 ((j%36)%3):=by rw [flushV,binary_exact _ _ _ (by rw [h2];simp [num,U];omega),h2];simp [num,U]
  change flushBits w=_
  rw [flushBits,flattenFields_exact]
  simp only [List.map_cons,List.map_nil,hD,hF1,hF2]
  rfl

theorem emitRow_exact (C:Code)(j:Nat)(hc:Legal .search C):
    emitRow (input C j)=rowBits .search (SourceOutputTransform.q stripFilter C)
      (SourceOutputTransform.row stripFilter C (j/36/3) (j/36%3) (j%36)):=by
  by_cases h:j/36/3<C.q
  · unfold emitRow sel SourceOutputTransform.row
    rw [if_pos ((live_exact C j hc).mpr h),if_pos h]
    exact liveBits_exact _ _ hc h
  · unfold emitRow sel SourceOutputTransform.row
    rw [if_neg (fun e=>h ((live_exact C j hc).mp e)),if_neg h]
    exact flushBits_exact _ _ hc

#print axioms emitRow_rep
#print axioms outVal_exact
#print axioms filter_exact
#print axioms liveBits_exact
#print axioms flushBits_exact
#print axioms emitRow_exact
end
end ATG.PaperII.ControllerStripNative
