import CanonicalDeferred3574
import ReplyFiber3574
import PaperIIDynamicConfigIndexFull
import PaperIIControllerPreCompose1068
namespace G3510
open G3494 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVConcreteBridge
open ATG.TwoSorted ATG.StandardV0 ATG.CanonicalStrings
open PaperI.Native PaperI.NativeFormula PaperI.TerminalFormula PaperI.LiveProof PaperI.StandardClocked PaperI.TransitionProof PaperI.RankFormula
open ATG.PaperII
open ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMRecordFields ATG.PaperII.PCMRecordCompose
open ATG.PaperII.PCMWordCompFull ATG.PaperII.ConePack
open ATG.PaperII.CanonicalClockNative (U)
open ATG.PaperII.CanonicalRecords (traceWord traceWord_valid)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

-- Numerical tuple fields are already canonical raw binary words for
-- E,F, and a PAID length carrier T.  The native simulator expects raw
-- unmarked F and unary physical t, not its compact binary magnitude.
def payTuple3582 (E F T:Nat):Word:=encode [E.bits,F.bits,T.bits]
def traceInput3582:Word→Word:=packFields [nth 0,fun w=>strip (nth 1 w),PCMTraceDims.unaryOf (nth 2)]
theorem traceInput_rep3582:WRep traceInput3582:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact nth_rep 0
  · exact wordComp strip _ PCMStrip.strip_rep (nth_rep 1)
  · exact PCMTraceDims.unaryOf_rep _ (nth_rep 2)

theorem traceInput_exact3582 (E F T:Nat)(C:PaperI.Native.Code)(raw:Bits)
    (hE:parseMarked .decision E.bits=some C)(hF:F.bits=mark raw):
    traceInput3582 (payTuple3582 E F T)=DynamicTraceAssembly.input C raw T.size:=by
  unfold traceInput3582 packFields payTuple3582 DynamicTraceAssembly.input
  simp only [List.map_cons,List.map_nil]
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  simp only [PCMTraceDims.unaryOf]
  rw [nth_encode _ _ (by simp),hF,strip]
  change encode [E.bits,(unmark (mark raw)).getD [],List.replicate T.bits.length true]=_
  rw [unmark_mark,ControllerPreCompose1068.parsed_exact _ _ _ hE,Nat.size_eq_bits_len]
  rfl

def rawFEmpty3582:Word→Bool:=ControllerWordOps.eq (nth 1) (fun _=>[])
theorem rawFEmpty_rep3582:BRep rawFEmpty3582:=
  ControllerWordOps.eq_rep _ _ (nth_rep 1) (ProducerBasic.const_rep [])

theorem rawFEmpty_exact3582 (E F T:Nat):
    rawFEmpty3582 (payTuple3582 E F T)=true↔F=0:=by
  unfold rawFEmpty3582 ControllerWordOps.eq payTuple3582
  rw [PCMRecordHeadStep.eqW_exact,nth_encode _ _ (by simp)]
  constructor
  · intro h
    change F.bits=[] at h
    have he:=decode_bits F
    rw [h] at he
    exact he.symm
  · rintro rfl
    change (0:Nat).bits=[]
    exact List.length_eq_zero_iff.mp (by rw [Nat.size_eq_bits_len];exact Nat.size_zero)

def paidNative3582 (f:Word→Word):Word→Word:=
  ControllerWordOps.sel rawFEmpty3582 (fun _=>[]) (fun w=>DynamicTraceAssembly.trace f (traceInput3582 w))
theorem paidNative_rep3582 (f:Word→Word)(hf:WRep f):WRep (paidNative3582 f):=
  ControllerWordOps.sel_rep _ _ _ rawFEmpty_rep3582 (ProducerBasic.const_rep [])
    (wordComp _ _ (DynamicTraceAssembly.trace_rep _ hf) traceInput_rep3582)

theorem paidNative_empty3582 (f:Word→Word)(E T:Nat):
    paidNative3582 f (payTuple3582 E 0 T)=[]:=by
  unfold paidNative3582 ControllerWordOps.sel
  rw [if_pos ((rawFEmpty_exact3582 _ _ _).mpr rfl)]

theorem paidNative_exact3582 (f:Word→Word)(hf:DynamicTraceAssembly.ActualRowAt f)
    (E F T:Nat)(C:PaperI.Native.Code)(raw:Bits)
    (hE:parseMarked .decision E.bits=some C)(hF:F.bits=mark raw):
    paidNative3582 f (payTuple3582 E F T)=traceWord C raw T.size:=by
  have hne:F≠0:=marked_nonzero3574 F |>.mp ((std_marked_exact (stdStr F)).mpr ⟨raw,hF⟩)
  unfold paidNative3582 ControllerWordOps.sel
  rw [if_neg (fun h=>hne ((rawFEmpty_exact3582 _ _ _).mp h))]
  change DynamicTraceAssembly.trace f (traceInput3582 (payTuple3582 E F T))=_
  rw [traceInput_exact3582 _ _ _ _ _ hE hF]
  exact DynamicTraceAssembly.trace_exact f hf C raw T.size (FairProducer.parsed_legal _ _ hE)

-- Actual standard producer exists in the historical native FP library.
-- Correctness is a full physical bit word, never a small access oracle.
theorem actual_paid_native3582:
    ∃ g:Word→Word,WRep g∧(∀E T:Nat,g (payTuple3582 E 0 T)=[])∧
      (∀E F T:Nat,∀C:PaperI.Native.Code,∀raw:Bits,
        parseMarked .decision E.bits=some C→F.bits=mark raw→
        g (payTuple3582 E F T)=traceWord C raw T.size):=by
  obtain ⟨f,hf,hrow⟩:=DynamicConfigIndexFull.actualRowAt_native
  exact ⟨paidNative3582 f,paidNative_rep3582 f hf,paidNative_empty3582 f,paidNative_exact3582 f hrow⟩

-- Any genuine accepted historical first record is exactly the canonical
-- simulator output on its actual elapsed (and original raw code).
theorem terminal_word_exact3582 (l:Lead)(c:Challenge)(r:Reply)(v:Bool)
    (h:actualTerminal l c r v):
    ∃C raw,parseMarked .decision l.E.bits=some C∧c.F.bits=mark raw∧
      r.Z.bits=traceWord C raw r.T.size:=by
  have hl:Eval listModel (dynamicEnv r.Q.size r.B.size r.N.size r.T.size)
      (traceStrings l.E.bits r.Z.bits c.F.bits) (firstRecord v):=
    (std_firstRecord_eval (stdStr l.E) (stdStr c.F) (stdStr r.Z)
      r.Q.size r.B.size r.N.size r.T.size v).mp h
  obtain ⟨C,raw,R,Z,cs,hp,hq,hb,hF,hn,hgood,hpack,hdecode,hfirst,hverdict⟩:=firstRecord_sound hl
  have hh:checkPackedTrace .decision l.E.bits (mark raw) r.T.size r.Z.bits=true:=by
    rw [hq,hb,hn,hF] at hl
    exact (valid_native_formula_exact hp).mp hl.1
  have hh':checkPackedTrace .decision l.E.bits (mark raw) r.T.size (traceWord C raw r.T.size)=true:=by
    rw [ControllerPreCompose1068.parsed_exact _ _ _ hp]
    exact traceWord_valid C raw r.T.size (FairProducer.parsed_legal _ _ hp)
  exact ⟨C,raw,hp,hF,packed_canonical_same hp hh hh'⟩

#print axioms traceInput_rep3582
#print axioms traceInput_exact3582
#print axioms rawFEmpty_exact3582
#print axioms paidNative_rep3582
#print axioms paidNative_exact3582
#print axioms actual_paid_native3582
#print axioms terminal_word_exact3582
end
end G3510
