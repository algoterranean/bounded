import PaperIIControllerRelocateRow
import PaperIIPCMNativeUnpair1065
/-! Literal source-normalization live-row compiler. The input contains
the actual native search row, physical word x and the virtual input
head. Destination and action bits are emitted in the true normalized
five-work decision code width; no source routine is evaluated. -/
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
namespace ATG.PaperII.ControllerNormalizeTranslate1066
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordLocal
open PCMRecordHeadStep PCMTraceDims PCMWordCompFull PCMRankWord ConePack
open Loader
abbrev U (n:Nat):Word:=List.replicate n true

def input (C:Code)(x:Word)(h:Nat)(r:Row):Word:=encode [U C.q,x,U h,PCMRecordCanonical.codeRecord C.q r]

def num (n:Nat):Word→Word:=fun _=>U n
def bit (n:Nat):Word→Word:=fun _=>beBits 2 n
theorem num_rep (n:Nat):WRep (num n):=ProducerBasic.const_rep _
theorem bit_rep (n:Nat):WRep (bit n):=ProducerBasic.const_rep _
def add (f g:Word→Word)(w:Word):Word:=f w++g w
theorem add_rep (f g:Word→Word)(hf:WRep f)(hg:WRep g):WRep (add f g):=
  ProducerClockFields.append_rep f g hf hg

theorem mul_unary (f g:Word→Word)(w:Word):mulWord f g w=U ((f w).length*(g w).length):=by
  unfold mulWord unaryOf PCMUnaryProduct.unaryProduct
  rw [(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]
  simp [U]

def headCap:Word→Word:=add (unaryOf (nth 1)) (num 1)
theorem headCap_rep:WRep headCap:=add_rep _ _ (unaryOf_rep _ (nth_rep 1)) (num_rep 1)
def widthX:Word→Word:=add headCap (num 1)
theorem widthX_rep:WRep widthX:=add_rep _ _ headCap_rep (num_rep 1)
def baseWord:Word→Word:=add (num 1) (mulWord (nth 0) widthX)
theorem baseWord_rep:WRep baseWord:=add_rep _ _ (num_rep 1) (mulWord_rep _ _ (nth_rep 0) widthX_rep)
def qWord:Word→Word:=add baseWord (num 5)
theorem qWord_rep:WRep qWord:=add_rep _ _ baseWord_rep (num_rep 5)

def rowArg:Word→Word:=packFields [nth 0,num 0,num 0,num 0,num 0,nth 3]
theorem rowArg_rep:WRep rowArg:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact nth_rep _ | exact num_rep _
def oldDest:Word→Word:=fun w=>ControllerRelocateRow.dest (rowArg w)
theorem oldDest_rep:WRep oldDest:=wordComp ControllerRelocateRow.dest rowArg ControllerRelocateRow.dest_rep rowArg_rep

def action (a:Nat)(w:Word):Word:=nth (a+1) (nth 3 w)
theorem action_rep (a:Nat):WRep (action a):=compose_nth_rep _ _

def hotHead (w:Word):Word:=CanonicalClockNative.oneHotWord (pairRaw (headCap w) (nth 2 w))
theorem hotHead_rep:WRep hotHead:=wordComp CanonicalClockNative.oneHotWord _
  CanonicalClockNative.oneHotWord_rep (PCMPairFull.pair _ _ headCap_rep (nth_rep 2))
def moved (w:Word):Word:=DynamicRowEmit.cappedPos true (pairRaw (hotHead w) (action 2 w))
theorem moved_rep:WRep moved:=wordComp (DynamicRowEmit.cappedPos true) _
  (DynamicRowEmit.cappedPos_rep true) (PCMPairFull.pair _ _ hotHead_rep (action_rep 2))
def live :Word→Word:=add (add (num 1) (mulWord oldDest widthX)) moved
theorem live_rep:WRep live:=add_rep _ _ (add_rep _ _ (num_rep 1) (mulWord_rep _ _ oldDest_rep widthX_rep)) moved_rep
def isLive (w:Word):Bool:=PCMNativeUnpair1065.less oldDest (nth 0) w
theorem isLive_rep:BRep isLive:=PCMNativeUnpair1065.less_rep _ _ oldDest_rep (nth_rep 0)
def target (w:Word):Word:=if isLive w then live w else baseWord w
theorem target_rep:WRep target:=PCMConditionalWord.ifWord_rep _ _ _ isLive_rep live_rep baseWord_rep
def rankWidth (w:Word):Word:=PCMEnum.wordAt (qWord w).length++[true]
theorem rankWidth_rep:WRep rankWidth:=ProducerClockFields.append_rep _ _
  (wordComp (fun u:Word=>PCMEnum.wordAt u.length) qWord PCMOrdinalFull.wordAt_rep qWord_rep)
  (ProducerBasic.const_rep _)
def destBits (w:Word):Word:=padded (pairRaw (target w) (rankWidth w))
theorem destBits_rep:WRep destBits:=wordComp padded _
  (padded_rep PCMPermitTableFull.table) (PCMPairFull.pair _ _ target_rep rankWidth_rep)

def outMove (w:Word):Word:=if eqConst [false,false] (action 5 w) then beBits 2 1 else beBits 2 2
theorem outMove_rep:WRep outMove:=PCMConditionalWord.ifWord_rep _ _ _
  (PCMBooleanComp.boolComp (eqConst [false,false]) (action 5) (eqConst_rep _) (action_rep 5))
  (bit_rep 1) (bit_rep 2)
def acts:Word→Word:=packFields [bit 0,action 5,action 0,action 1,bit 1,bit 1,bit 1,outMove,action 3,action 4,bit 2]
theorem acts_rep:WRep acts:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bit_rep 0
  · exact action_rep 5
  · exact action_rep 0
  · exact action_rep 1
  · exact bit_rep 1
  · exact bit_rep 1
  · exact bit_rep 1
  · exact outMove_rep
  · exact action_rep 3
  · exact action_rep 4
  · exact bit_rep 2
def actionBits (w:Word):Word:=PCMFlattenFull.flatten (acts w)
theorem actionBits_rep:WRep actionBits:=wordComp PCMFlattenFull.flatten acts PCMFlattenFull.flatten_rep acts_rep
def translatedRow :Word→Word:=add destBits actionBits
theorem translatedRow_rep:WRep translatedRow:=add_rep _ _ destBits_rep actionBits_rep

theorem fields_exact (C:Code)(x:Word)(h:Nat)(r:Row):
    nth 0 (input C x h r)=U C.q ∧ nth 1 (input C x h r)=x ∧
    nth 2 (input C x h r)=U h ∧ nth 3 (input C x h r)=PCMRecordCanonical.codeRecord C.q r:=
  ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩

theorem base_exact (C:Code)(x:Word)(h:Nat)(r:Row):
    baseWord (input C x h r)=U (NormalizedSearch.base C x):=by
  obtain ⟨h0,h1,h2,h3⟩:=fields_exact C x h r
  have hw:(widthX (input C x h r)).length=x.length+2:=by
    simp [widthX,headCap,add,num,unaryOf,h1,U]
  rw [baseWord,add,num,mul_unary,h0,hw]
  simp only [U,List.length_replicate,NormalizedSearch.base,NormalizedSearch.W]
  rw [←List.replicate_add]

theorem q_exact (C:Code)(x:Word)(h:Nat)(r:Row):
    qWord (input C x h r)=U (NormalizedSearch.q C x):=by
  rw [qWord,add,base_exact,num,NormalizedSearch.q]
  exact (List.replicate_add _ _ _).symm

theorem dest_exact (C:Code)(x:Word)(h:Nat)(r:Row)(hr:r.dest≤C.q+1):
    oldDest (input C x h r)=U r.dest:=by
  obtain ⟨h0,h1,h2,h3⟩:=fields_exact C x h r
  have he:rowArg (input C x h r)=ControllerRelocateRow.input C.q 0 0 0 0 r:=by
    simp [rowArg,packFields,h0,h3,num,U,ControllerRelocateRow.input,CanonicalClockNative.U]
  rw [oldDest,he]
  exact ControllerRelocateRow.dest_exact _ _ _ _ _ _ hr

theorem action_exact (C:Code)(x:Word)(h:Nat)(r:Row)(a:Nat)(ha:a<r.actions.length):
    action a (input C x h r)=beBits 2 (r.actions.getD a 0):=by
  rw [action,(fields_exact C x h r).2.2.2,PCMRecordCanonical.action_nth _ _ _ ha]

theorem clipped_exact (N h a:Nat)(hh:h≤N)(ha:a<3):
    DynamicRowEmit.cappedPos true (pairRaw (oneHot (N+1) h) (beBits 2 a))=U (min N (moveHead h a)):=by
  let w:=pairRaw (oneHot (N+1) h) (beBits 2 a)
  have hM:DynamicRowEmit.movedPos w=U (moveHead h a):=
    DynamicRowEmit.movedPos_exact N h a (by omega) ha
  have hC:(DynamicRowEmit.hotCap w).length=N:=DynamicRowEmit.hotCap_exact N h a
  show DynamicRowEmit.cappedPos true w = _
  unfold DynamicRowEmit.cappedPos
  simp only [Bool.true_eq, if_true]
  by_cases hm:moveHead h a≤N
  · have hc:PCMRecordLengthOrder.lenLE DynamicRowEmit.movedPos DynamicRowEmit.hotCap w=true:=
      (PCMRecordLengthOrder.lenLE_exact _ _ _).mpr (by
        rw [hM,hC];simp only [U,List.length_replicate];exact hm)
    rw [if_pos hc,hM,Nat.min_eq_right hm]
  · have hc:PCMRecordLengthOrder.lenLE DynamicRowEmit.movedPos DynamicRowEmit.hotCap w=false:=
      Bool.eq_false_iff.mpr (fun e=>hm (by
        have hh:=(PCMRecordLengthOrder.lenLE_exact _ _ _).mp e
        rw [hM,hC] at hh
        simpa only [U,List.length_replicate] using hh))
    rw [if_neg (by rw [hc];decide),hC,Nat.min_eq_left (by omega : N≤moveHead h a)]
    rfl

theorem hot_exact (C:Code)(x:Word)(h:Nat)(r:Row):
    hotHead (input C x h r)=oneHot (x.length+2) h:=by
  obtain ⟨_,h1,hH,_⟩:=fields_exact C x h r
  have hCap:headCap (input C x h r)=U (x.length+1):=by
    simp [headCap,add,unaryOf,h1,num,U,List.replicate_add]
  rw [hotHead,hCap,hH]
  change CanonicalClockNative.oneHotWord (pairRaw (CanonicalClockNative.U (x.length+1)) (CanonicalClockNative.U h))=_
  rw [CanonicalClockNative.oneHotWord_exact]

theorem moved_exact (C:Code)(x:Word)(h:Nat)(r:Row)(hh:h≤x.length+1)(hr:rowOK .search C.q r=true):
    moved (input C x h r)=U (moveInput x.length h (r.actions.getD 2 1)):=by
  obtain ⟨_,hL,hA⟩:=(rowOK_iff .search C.q r).mp hr
  have h2:2<r.actions.length:=by rw [hL];decide
  have he:r.actions.getD 2 1=r.actions.getD 2 0:=by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h2]
  have ha:r.actions.getD 2 0<3:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h2]
    exact hA _ (List.getElem_mem h2)
  rw [moved,hot_exact,action_exact _ _ _ _ _ h2,he]
  exact clipped_exact (x.length+1) h _ hh ha

theorem target_exact (C:Code)(x:Word)(h:Nat)(r:Row)(hh:h≤x.length+1)(hr:rowOK .search C.q r=true):
    target (input C x h r)=U (NormalizedSearch.translate C x h r).dest:=by
  have hD: r.dest≤C.q+1:=((rowOK_iff _ _ _).mp hr).1
  have hd:=dest_exact C x h r hD
  have h0: nth 0 (input C x h r)=U C.q:=(fields_exact C x h r).1
  have h1: nth 1 (input C x h r)=x:=(fields_exact C x h r).2.1
  have hl:isLive (input C x h r)=true ↔ r.dest<C.q:=by
    rw [isLive,PCMNativeUnpair1065.less_exact,hd,h0]
    simp [U]
  have hw:widthX (input C x h r)=U (x.length+2):=by
    simp only [widthX,headCap,add,unaryOf,h1,num,U]
    rw [←List.replicate_add,←List.replicate_add]
  unfold target
  by_cases hL:r.dest<C.q
  · rw [if_pos (hl.mpr hL),live,add,add,num,mul_unary,hd,hw,moved_exact C x h r hh hr]
    simp only [NormalizedSearch.translate,NormalizedSearch.liveState,if_pos hL,NormalizedSearch.W,U,List.length_replicate]
    rw [←List.replicate_add,←List.replicate_add]
  · rw [if_neg (fun e=>hL (hl.mp e)),base_exact]
    simp [NormalizedSearch.translate,NormalizedSearch.liveState,hL]

theorem width_exact (C:Code)(x:Word)(h:Nat)(r:Row):
    (rankWidth (input C x h r)).length=width (NormalizedSearch.q C x):=by
  rw [rankWidth,q_exact]
  simp [U,PCMTraceDims.ordinal_width]

theorem destBits_exact (C:Code)(x:Word)(h:Nat)(r:Row)(hh:h≤x.length+1)(hr:rowOK .search C.q r=true):
    destBits (input C x h r)=beBits (width (NormalizedSearch.q C x)) (NormalizedSearch.translate C x h r).dest:=by
  unfold destBits
  rw [target_exact _ _ _ _ hh hr]
  have hB:(NormalizedSearch.translate C x h r).dest≤NormalizedSearch.base C x:=
    NormalizedSearch.dest_bound C x r.dest (moveInput x.length h (r.actions.getD 2 1))
      (by unfold NormalizedSearch.W;have := moveInput_bound x.length h (r.actions.getD 2 1);omega)
  have ht:(NormalizedSearch.translate C x h r).dest≤NormalizedSearch.q C x+1:=by unfold NormalizedSearch.q;omega
  rw [padded_beBits _ _ (by rw [width_exact];simp only [U,List.length_replicate];exact ht.trans_lt (width_bound _)),width_exact]
  simp [U]

#print axioms mul_unary
#print axioms baseWord_rep
#print axioms oldDest_rep
#print axioms moved_rep
#print axioms target_rep
#print axioms destBits_rep
#print axioms actionBits_rep
#print axioms translatedRow_rep
#print axioms fields_exact
#print axioms base_exact
#print axioms q_exact
#print axioms dest_exact
#print axioms action_exact
#print axioms clipped_exact
#print axioms hot_exact
#print axioms moved_exact
#print axioms target_exact
#print axioms destBits_exact
end ATG.PaperII.ControllerNormalizeTranslate1066
