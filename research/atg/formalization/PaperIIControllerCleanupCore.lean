import PaperIIControllerWordOps
import PaperIINormalizedSearch

/-! Actual variable-width setup and cleanup physical row serialization
for the normalized native search controller. The literal base/phase
and four scanned trits are supplied as unary fields. A finite nested
native condition selects exactly the original cleanup branch; its
destination is encoded at the actual new state width and every action
is the actual two-bit trit. -/
namespace ATG.PaperII.ControllerCleanupRows
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordHeadStep
open ControllerWordOps PCMWordCompFull
open CanonicalClockNative (U)
open ConePack
set_option maxHeartbeats 200000

def input (b p o a c t:Nat):Word:=encode [U b,U p,U o,U a,U c,U t]

def offset (j:Nat):WF:=plus (nth 0) (num j)
theorem offset_rep (j:Nat):WRep (offset j):=plus_rep _ _ (nth_rep 0) (num_rep j)
def total:WF:=offset 5
def rowWidthW:WF:=widthOf total
theorem rowWidthW_rep:WRep rowWidthW:=widthOf_rep _ (offset_rep 5)

def actionBits (f:WF):WF:=binary f (num 2)
theorem actionBits_rep (f:WF)(hf:WRep f):WRep (actionBits f):=binary_rep _ _ hf (num_rep 2)

def actionWords (fs:List WF):WF:=packFields (fs.map actionBits)
theorem actionWords_rep (fs:List WF)(h:∀ f∈fs,WRep f):WRep (actionWords fs):=by
  apply packFields_rep
  intro g hg
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hg
  exact actionBits_rep f (h f hf)

def actionBody (fs:List WF):WF:=fun w=>PCMFlattenFull.flatten (actionWords fs w)
theorem actionBody_rep (fs:List WF)(h:∀ f∈fs,WRep f):WRep (actionBody fs):=
  wordComp PCMFlattenFull.flatten (actionWords fs) PCMFlattenFull.flatten_rep (actionWords_rep fs h)

def emit (d:WF)(fs:List WF):WF:=fun w=>binary d rowWidthW w++actionBody fs w
theorem emit_rep (d:WF)(fs:List WF)(hd:WRep d)(h:∀ f∈fs,WRep f):WRep (emit d fs):=
  ProducerClockFields.append_rep _ _ (binary_rep _ _ hd rowWidthW_rep) (actionBody_rep fs h)

theorem input_nth0 (b p o a c t:Nat):nth 0 (input b p o a c t)=U b:=nth_encode _ _ (by simp)
theorem input_nth1 (b p o a c t:Nat):nth 1 (input b p o a c t)=U p:=nth_encode _ _ (by simp)
theorem input_nth2 (b p o a c t:Nat):nth 2 (input b p o a c t)=U o:=nth_encode _ _ (by simp)
theorem input_nth3 (b p o a c t:Nat):nth 3 (input b p o a c t)=U a:=nth_encode _ _ (by simp)
theorem input_nth4 (b p o a c t:Nat):nth 4 (input b p o a c t)=U c:=nth_encode _ _ (by simp)
theorem input_nth5 (b p o a c t:Nat):nth 5 (input b p o a c t)=U t:=nth_encode _ _ (by simp)

theorem offset_exact (b p o a c t j:Nat):offset j (input b p o a c t)=U (b+j):=by
  exact plus_U _ _ _ _ _ (input_nth0 ..) (by rfl)

theorem width_exact (b p o a c t:Nat):(rowWidthW (input b p o a c t)).length=width (b+5):=by
  unfold rowWidthW
  rw [widthOf_len,total,offset_exact]
  simp [U]

theorem actionBody_exact (fs:List WF)(w:Word)
    (h:∀ f∈fs,(f w).length<3):
    actionBody fs w=blocks (beBits 2) (fs.map (fun f=>(f w).length)) :=by
  rw [actionBody,actionWords,packFields,PCMFlattenFull.flatten_encoded]
  unfold blocks
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro f hf
  change binary f (num 2) w=beBits 2 (f w).length
  have hh:(f w).length<2^(num 2 w).length:=by
    have:=h f hf
    change (f w).length<2^(U 2).length
    simp [U];omega
  simpa [num,U] using binary_exact f (num 2) w hh

theorem emit_exact (b p o a c t D:Nat)(d:WF)(fs:List WF)
    (hd:d (input b p o a c t)=U D)(hD:D≤b+6)
    (h:∀ f∈fs,(f (input b p o a c t)).length<3):
    emit d fs (input b p o a c t)=
      rowBits .decision (b+5) ⟨D,fs.map (fun f=>(f (input b p o a c t)).length)⟩ :=by
  let w:=input b p o a c t
  have hw:(rowWidthW w).length=width (b+5):=width_exact ..
  have hh:(d w).length<2^(rowWidthW w).length:=by
    rw [hw,hd]
    simp only [U,List.length_replicate]
    exact hD.trans_lt (width_bound (b+5))
  simp [emit,binary_exact d rowWidthW w hh,hw,hd,U,actionBody_exact fs w h,rowBits,w]

def eqOffset (j:Nat):Word→Bool:=eq (nth 1) (offset j)
theorem eqOffset_rep (j:Nat):BRep (eqOffset j):=eq_rep _ _ (nth_rep 1) (offset_rep j)
def eqTimer (j:Nat):Word→Bool:=eq (nth 5) (num j)
theorem eqTimer_rep (j:Nat):BRep (eqTimer j):=eq_rep _ _ (nth_rep 5) (num_rep j)

theorem eqOffset_exact (b p o a c t j:Nat):eqOffset j (input b p o a c t)=decide (p=b+j):=by
  simp only [eqOffset,eq,eqW,eqPair,left_pair,right_pair,input_nth1,offset_exact]
  exact CanonicalClockNative.unary_eq _ _
theorem eqTimer_exact (b p o a c t j:Nat):eqTimer j (input b p o a c t)=decide (t=j):=by
  simp only [eqTimer,eq,eqW,eqPair,left_pair,right_pair,input_nth5,num]
  exact CanonicalClockNative.unary_eq _ _

def A0:List WF:=[num 0,nth 2,nth 3,nth 4,nth 5,num 1,num 1,num 1,num 1,num 1,num 0]
def A1:List WF:=[num 0,nth 2,nth 3,nth 4,num 1,num 1,num 1,num 0,num 0,num 0,num 0]
def A2:List WF:=[num 0,nth 2,nth 3,nth 4,nth 5,num 1,num 1,num 1,num 1,num 1,num 1]
def A3:List WF:=[num 0,nth 2,num 0,num 0,num 0,num 1,num 1,num 1,num 1,num 1,num 1]
def A4:List WF:=[num 0,nth 2,num 0,num 0,nth 5,num 1,num 1,num 1,num 2,num 2,num 2]
def A5:List WF:=[num 0,nth 2,num 0,num 0,num 0,num 1,num 1,num 1,num 0,num 0,num 0]
def AS:List WF:=[num 0,num 0,num 0,num 0,num 2,num 1,num 1,num 1,num 1,num 1,num 2]

#print axioms actionBits_rep
#print axioms actionWords_rep
#print axioms emit_rep
#print axioms offset_exact
#print axioms width_exact
#print axioms actionBody_exact
#print axioms emit_exact
#print axioms eqOffset_exact
#print axioms eqTimer_exact
end ATG.PaperII.ControllerCleanupRows
