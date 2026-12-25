import PaperIISourceGenericIteration
import PaperIISourceNativeRecStep
set_option maxHeartbeats 500000
namespace ATG.PaperII.SourceGuardedIteration
open PaperI.Native PCMKernelClosure PCMTraceDims SourceNativeRecStep
open SourceGenericIteration SourceRecursionPlan
noncomputable section

def capWord (d:Nat)(w:Word):Word:=List.replicate ((w.length+2)^d) true
theorem capWord_rep (d:Nat):WRep (capWord d):=by
  induction d with
  | zero=>exact ProducerBasic.const_rep [true]
  | succ d ih=>
    let base:=fun w:Word=>List.replicate (w.length+2) true
    have hbase:WRep base:=by
      have h:=ProducerClockFields.append_rep (unaryOf id) (fun _=>[true,true])
        (unaryOf_rep id PCMIdentity.identity_rep) (ProducerBasic.const_rep [true,true])
      have he:(fun w=>unaryOf id w++[true,true])=base:=by
        funext w
        change List.replicate w.length true++[true,true]=List.replicate (w.length+2) true
        rw [show ([true,true]:Word)=List.replicate 2 true by rfl,←List.replicate_add]
      rwa [he] at h
    have hm:=mulWord_rep (capWord d) base ih hbase
    have he:mulWord (capWord d) base=capWord (d+1):=by
      funext w
      unfold mulWord unaryOf PCMUnaryProduct.unaryProduct
      rw [(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]
      simp [capWord,base,Nat.pow_succ]
    rwa [he] at hm

def clamped (cap:Word)(value:Word):Word:=saturatingTake (pairRaw cap value)
theorem clamped_exact (cap value:Word):clamped cap value=value.take cap.length:=by
  unfold clamped saturatingTake
  have hl:left (pairRaw cap value)=cap:=left_pair _ _
  have hr:right (pairRaw cap value)=value:=right_pair _ _
  by_cases h:cap.length≤value.length
  · have he:PCMRecordLengthOrder.lenLE left right (pairRaw cap value)=true:=
      (PCMRecordLengthOrder.lenLE_exact _ _ _).mpr (by rwa [hl,hr])
    rw [if_pos he,PCMRecordSlices.takeBy_exact _ _ _ (by rwa [hl,hr]),hl,hr]
  · have he:PCMRecordLengthOrder.lenLE left right (pairRaw cap value)=false:=
      Bool.eq_false_iff.mpr (fun e=>h (by have hh:=(PCMRecordLengthOrder.lenLE_exact _ _ _).mp e; rwa [hl,hr] at hh))
    rw [he,hr]
    simp [List.take_of_length_le (by omega : value.length ≤ cap.length)]
theorem clamped_rep (f g:Word→Word)(hf:WRep f)(hg:WRep g):WRep (fun w=>clamped (f w) (g w)):=
  PCMWordCompFull.wordComp saturatingTake _ saturatingTake_rep (PCMPairFull.pair _ _ hf hg)

def capAt (d:Nat)(w:Word):Word:=capWord d (right w)
def guardedInit (d:Nat)(init:Word→Word)(w:Word):Word:=
  pairRaw (capAt d w) (clamped (capAt d w) (init (right w)))
def guardedBody (body:Word→Word)(w:Word):Word:=
  pairRaw (left w) (clamped (left w) (body (right w)))
theorem guardedInit_rep (d:Nat)(init:Word→Word)(h:WRep init):WRep (guardedInit d init):=by
  have hc:WRep (capAt d):=PCMWordCompFull.wordComp (capWord d) right (capWord_rep d) PCMRight.right_rep
  have hi:=PCMWordCompFull.wordComp init right h PCMRight.right_rep
  exact PCMPairFull.pair _ _ hc (clamped_rep _ _ hc hi)
theorem guardedBody_rep (body:Word→Word)(h:WRep body):WRep (guardedBody body):=
  PCMPairFull.pair _ _ PCMLeft.left_rep
    (clamped_rep _ _ PCMLeft.left_rep (PCMWordCompFull.wordComp body right h PCMRight.right_rep))

def recurrence (init body:Word→Word)(params:Word):Nat→Word
  | 0=>init params
  | i+1=>body (recurrence init body params i)

def boundedRec (d:Nat)(init body:Word→Word)(params:Word):Nat→Word
  | 0=>clamped (capWord d params) (init params)
  | i+1=>clamped (capWord d params) (body (boundedRec d init body params i))

theorem state_exact (d:Nat)(init body:Word→Word)(n i:Nat)(params:Word):
    sequence (guardedInit d init) (guardedBody body) n params i=
    pairRaw (capWord d params) (boundedRec d init body params i):=by
  induction i with
  | zero=>simp [SourceGenericIteration.sequence,guardedInit,capAt,boundedRec,right_pair]
  | succ i ih=>simp [SourceGenericIteration.sequence,guardedBody,ih,boundedRec,left_pair,right_pair]

theorem boundedRec_length (d:Nat)(init body:Word→Word)(params:Word)(i:Nat):
    (boundedRec d init body params i).length≤(params.length+2)^d:=by
  cases i <;> simp [boundedRec,clamped_exact,capWord,List.length_take]

theorem sequence_bound (d:Nat)(init body:Word→Word)(n i:Nat)(params:Word):
    (sequence (guardedInit d init) (guardedBody body) n params i).length+2≤
      ((pairRaw (List.replicate n true) params).length+2)^(d+3):=by
  rw [state_exact,pairRaw_length]
  let b:=(pairRaw (List.replicate n true) params).length+2
  have hb:2≤b:=by dsimp [b];omega
  have hP:params.length+2≤b:=by simp [b,pairRaw_length] <;> omega
  have hp: (params.length+2)^d≤b^d:=Nat.pow_le_pow_left hP d
  have hi:=boundedRec_length d init body params i
  have h0:1≤b^d:=Nat.one_le_pow _ _ (by omega)
  have h3:6≤b^3:=(show 6≤2^3 by decide).trans (Nat.pow_le_pow_left hb 3)
  have hm:=Nat.mul_le_mul_left (b^d) h3
  change 2*(capWord d params).length+(boundedRec d init body params i).length+1+2≤b^(d+3)
  rw [Nat.pow_add]
  simp only [capWord,List.length_replicate]
  omega

/-- Genuine all-input bounded-state wrapper. The cap word is retained in
the actual state and raw truncation never invents a result. On inputs
where actual unbounded sequence already fits, there is no truncation. -/
theorem guarded_iteration (d:Nat)(init body:Word→Word)(hi:WRep init)(hb:WRep body):
    ∃ f:Word→Word,WRep f ∧ ∀ n params,
      f (pairRaw (List.replicate n true) params)=boundedRec d init body params n:=by
  obtain ⟨g,hg,eg⟩:=generic_iteration_wrep (guardedInit d init) (guardedBody body)
    (guardedInit_rep d init hi) (guardedBody_rep body hb) (d+3)
    (fun n params i _=>sequence_bound d init body n i params)
  refine ⟨fun w=>right (g w),PCMWordCompFull.wordComp right g PCMRight.right_rep hg,fun n params=>?_⟩
  change right (g (pairRaw (List.replicate n true) params))=_
  rw [eg,state_exact,right_pair]

theorem boundedRec_exact (d:Nat)(init body:Word→Word)(params:Word)(n:Nat)
    (h:∀ i≤n,(recurrence init body params i).length≤(params.length+2)^d):
    boundedRec d init body params n=recurrence init body params n:=by
  induction n with
  | zero=>
    have h0:=h 0 (by omega)
    change (init params).length≤(params.length+2)^d at h0
    simp [boundedRec,recurrence,clamped_exact,capWord,List.take_of_length_le h0]
  | succ n ih=>
    have hI:=ih (fun i hi=>h i (by omega))
    have hs:=h (n+1) (by omega)
    change (body (recurrence init body params n)).length≤(params.length+2)^d at hs
    simp [boundedRec,recurrence,clamped_exact,capWord,hI,List.take_of_length_le hs]

theorem guarded_iteration_exact (d:Nat)(init body:Word→Word)(hi:WRep init)(hb:WRep body):
    ∃ f:Word→Word,WRep f ∧ ∀ n params,
      (∀ i≤n,(recurrence init body params i).length≤(params.length+2)^d)→
      f (pairRaw (List.replicate n true) params)=recurrence init body params n:=by
  obtain ⟨f,hf,ef⟩:=guarded_iteration d init body hi hb
  exact ⟨f,hf,fun n p h=>(ef n p).trans (boundedRec_exact d init body p n h)⟩
#print axioms capWord_rep
#print axioms sequence_bound
#print axioms guarded_iteration
#print axioms boundedRec_exact
#print axioms guarded_iteration_exact
end
end ATG.PaperII.SourceGuardedIteration
