import PaperIIPCMOnlyPreSpec1067
set_option maxHeartbeats 700000
namespace ATG.PaperII.ControllerPreCompose1068
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open CanonicalClockNative (U)
open ControllerWordOps ControllerSourceAtFinish ControllerUnaryDivision
open ConePack Loader
noncomputable section

def degree : WF := plus (PCMTraceDims.unaryOf (nth 1)) (num 1)
theorem degree_rep : WRep degree := plus_rep _ _
  (PCMTraceDims.unaryOf_rep _ (nth_rep 1)) (num_rep 1)
theorem degree_exact (E:Word)(e:Nat) : degree (preInput E e)=U (e+1) := by
  unfold degree
  apply plus_U
  · have h:nth 1 (preInput E e)=U e:=nth_encode _ _ (by simp)
    simp [h,PCMTraceDims.unaryOf,U]
  · rfl

def evenDegree : Word→Bool := eq (mod 2 degree) (num 0)
theorem evenDegree_rep : BRep evenDegree := eq_rep _ _ (mod_rep _ _ degree_rep) (num_rep 0)
def orientation : WF := sel evenDegree (fun _=>[true]) (fun _=>[false])
theorem orientation_rep : WRep orientation :=
  sel_rep _ _ _ evenDegree_rep (ProducerBasic.const_rep _) (ProducerBasic.const_rep _)
theorem orientation_exact (E:Word)(e:Nat): orientation (preInput E e)=[PCMTwoClockWrapper.swap (e+1)] := by
  let w:=preInput E e
  have hm:mod 2 degree w=U ((e+1)%2):=by
    unfold mod
    rw [degree_exact,modConst_exact _ _ (by decide)]
    simp [U]
  have he:evenDegree w=decide ((e+1)%2=0):=by
    unfold evenDegree eq PCMRecordHeadStep.eqW eqPair
    rw [left_pair,right_pair,hm]
    have h:(e+1)%2=0∨(e+1)%2=1:=by omega
    rcases h with h|h <;> rw [h] <;> simp [num,U]
  change orientation w=_
  simp [orientation,sel,he,PCMTwoClockWrapper.swap]
  split <;> simp [*]

def buffered : WF := fun w=>ControllerSearchBuffer.serialize (nth 0 w)
theorem buffered_rep : WRep buffered := wordComp ControllerSearchBuffer.serialize (nth 0) ControllerSearchBuffer.serialize_rep (nth_rep 0)
theorem buffered_exact (C:Code)(hc:Legal .search C)(e:Nat):
    buffered (preInput (markedCode .search C) e)=markedCode .decision
      (PCMDecisionFull.code (PCMSearchBuffer.spec (PCMSearchDecode.decode C hc))) := by
  have h:nth 0 (preInput (markedCode .search C) e)=markedCode .search C:=nth_encode _ _ (by simp)
  rw [buffered,h,ControllerSearchBuffer.serialize_exact _ hc]

def timed (t:WF):WF:=fun w=>t (buffered w)
theorem timed_rep (t:WF)(ht:WRep t):WRep (timed t):=wordComp t buffered ht buffered_rep

def clockInput (t:WF):WF:=packFields [timed t,degree]
theorem clockInput_rep (t:WF)(ht:WRep t):WRep (clockInput t):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  exact timed_rep _ ht
  exact degree_rep

def clocked (t c:WF):WF:=fun w=>c (clockInput t w)
theorem clocked_rep (t c:WF)(ht:WRep t)(hc:WRep c):WRep (clocked t c):=wordComp c (clockInput t) hc (clockInput_rep _ ht)

def wrapInput (t c:WF):WF:=packFields [clocked t c,orientation]
theorem wrapInput_rep (t c:WF)(ht:WRep t)(hc:WRep c):WRep (wrapInput t c):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  exact clocked_rep _ _ ht hc
  exact orientation_rep

def compile (t c r:WF):WF:=fun w=>r (wrapInput t c w)
theorem compile_rep (t c r:WF)(ht:WRep t)(hc:WRep c)(hr:WRep r):WRep (compile t c r):=wordComp r (wrapInput t c) hr (wrapInput_rep _ _ ht hc)

/-- Fixed-width chunks of a fully occupied tape reassemble to the original
word; no canonicalized padding or loss of raw input bits. -/
theorem partition_exact (w:Word)(n b:Nat)(h:w.length=n*b):
    ((List.range n).map (fun i=>(w.drop (i*b)).take b)).flatten=w:=by
  induction n generalizing w with
  | zero => simp at h; simp [h]
  | succ n ih =>
    have hd:(w.drop b).length=n*b:=by rw [List.length_drop,h,Nat.succ_mul];omega
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.flatten_cons]
    simp only [Nat.zero_mul,List.drop_zero,Function.comp_def,Nat.succ_mul]
    have hs: (List.range n).map (fun i=> (w.drop (i*b+b)).take b)=
      (List.range n).map (fun i=> ((w.drop b).drop (i*b)).take b):=by
      apply List.map_congr_left
      intro i hi
      rw [List.drop_drop,Nat.add_comm]
    rw [hs,ih _ hd,List.take_append_drop]

theorem literal_row_reencode (k:Kind)(q:Nat)(a:Word)(h:a.length=rowWidth k q):
    rowBits k q ⟨beValue (a.take (width q)),(List.range (fields k)).map
      (fun j=>beValue ((a.drop (width q+2*j)).take 2))⟩=a:=by
  have hd:(a.take (width q)).length=width q:=by rw [List.length_take,h,rowWidth];omega
  have ht:(a.drop (width q)).length=fields k*2:=by rw [List.length_drop,h,rowWidth];omega
  have h1:beBits (width q) (beValue (a.take (width q)))=a.take (width q):=by
    simpa only [hd] using PCMCodeTable.beBits_roundtrip (a.take (width q))
  unfold rowBits blocks
  simp only [List.map_map,Function.comp_def,h1]
  have he: (List.range (fields k)).map (fun j=>beBits 2 (beValue ((a.drop (width q+2*j)).take 2)))=
    (List.range (fields k)).map (fun j=>((a.drop (width q)).drop (j*2)).take 2):=by
    apply List.map_congr_left
    intro j hj
    have hj':j<fields k:=List.mem_range.mp hj
    have hl:((a.drop (width q+2*j)).take 2).length=2:=by
      rw [List.length_take,List.length_drop,h,rowWidth];omega
    rw [List.drop_drop,Nat.mul_comm j 2]
    simpa only [hl] using PCMCodeTable.beBits_roundtrip ((a.drop (width q+2*j)).take 2)
  rw [he,partition_exact _ _ _ ht,List.take_append_drop]

theorem parsed_exact (k:Kind)(E:Word)(C:Code)(h:parseMarked k E=some C):
    E=markedCode k C:=by
  obtain ⟨D,hE,hq,hD,hR,hall⟩:=parseMarked_exact h
  have hc:bodyBits k C.q C.rows=D:=by
    rw [hR]
    unfold bodyBits blocks bodyRows
    rw [List.map_map]
    have he:(List.range (C.q*scans k)).map (rowBits k C.q ∘ rowFrom k C.q D)=
      (List.range (C.q*scans k)).map (fun i=>(D.drop (i*rowWidth k C.q)).take (rowWidth k C.q)):=by
      apply List.map_congr_left
      intro i hi
      have hi':i<C.q*scans k:=List.mem_range.mp hi
      have hl:((D.drop (i*rowWidth k C.q)).take (rowWidth k C.q)).length=rowWidth k C.q:=by
        rw [List.length_take,List.length_drop,hD]
        have hm:(i+1)*rowWidth k C.q≤(C.q*scans k)*rowWidth k C.q:=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,Nat.one_mul] at hm
        omega
      exact literal_row_reencode _ _ _ hl
    rw [he,partition_exact _ _ _ hD]
  rw [hE,markedCode,hc]

theorem compile_exact (t c r:WF)
    (ht:∀ P:PCMDecisionFull.Spec,t (markedCode .decision (PCMDecisionFull.code P))=
      markedCode .decision (PCMDecisionTwin.code (PCMTimedSimulator.spec P)))
    (hc:∀ (P:PCMDecisionFull.Spec)(d:Nat),c (encode [markedCode .decision
       (PCMDecisionTwin.code (PCMTimedSimulator.spec P)),U d])=
       markedCode .decision (PCMDecisionTwin.code (PCMTwoClockWrapper.spec P d)))
    (hr:∀ (P:PCMDecisionTwin.Spec)(M:Bool),r (encode [markedCode .decision
       (PCMDecisionTwin.code P),[M]])=markedCode .search (PCMSearchTwin.code (PCMSearchWrapper.spec P M))):
    PreExact (compile t c r):=by
  intro E C e h
  have he:E=markedCode .search C:=by
    exact parsed_exact _ _ _ h
  subst E
  let hC:=PCMSearchDecode.parsed_legal h
  let P:=PCMSearchBuffer.spec (PCMSearchDecode.decode C hC)
  let w:=preInput (markedCode .search C) e
  have hB:buffered w=markedCode .decision (PCMDecisionFull.code P):=buffered_exact C hC e
  have ht':timed t w=markedCode .decision (PCMDecisionTwin.code (PCMTimedSimulator.spec P)):=by
    rw [timed,hB,ht]
  have hCI:clockInput t w=encode [markedCode .decision (PCMDecisionTwin.code (PCMTimedSimulator.spec P)),U (e+1)]:=by
    simp only [clockInput,packFields,List.map_cons,List.map_nil,ht',show degree w=U (e+1) from degree_exact _ _]
  have hc':clocked t c w=markedCode .decision (PCMDecisionTwin.code (PCMTwoClockWrapper.spec P (e+1))):=by
    rw [clocked,hCI,hc]
  have hRI:wrapInput t c w=encode [markedCode .decision (PCMDecisionTwin.code (PCMTwoClockWrapper.spec P (e+1))),[PCMTwoClockWrapper.swap (e+1)]]:=by
    simp only [wrapInput,packFields,List.map_cons,List.map_nil,hc',show orientation w=[PCMTwoClockWrapper.swap (e+1)] from orientation_exact _ _]
  change compile t c r w=_
  rw [compile,hRI,hr]
  rfl

#print axioms degree_rep
#print axioms orientation_exact
#print axioms compile_rep
#print axioms parsed_exact
#print axioms compile_exact
end
end ATG.PaperII.ControllerPreCompose1068
