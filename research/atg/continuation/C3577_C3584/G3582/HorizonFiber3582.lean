import PaidTraceModel3582
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVFOL ATG.BinaryPVConcreteBridge
open G3494 ATG.TwoSorted ATG.StandardV0
open PaperI.Native PaperI.NativeFormula PaperI.TerminalFormula PaperI.StandardClocked
open ATG.PaperII.CanonicalRecords (traceWord traceWord_valid)
open ATG.PaperII ATG.PaperII.PCMKernelClosure
noncomputable section
set_option maxHeartbeats 3500000


-- Precisely the exact decoded numerical specialization of the earlier
-- WRepRepresented2458.wrep_tuple_decoded_formed, stated without importing
-- the currently unavailable OLean prerequisites.
def PaidCompiler3582:Prop:=
  ∀g:Word→Word,WRep g→∃t:Term 3,∀E F T:Nat,
    evalTerm t ![E,F,T]=decodeBits (g (payTuple3582 E F T))

theorem paidTraceRep_from_compiler3582 (hc:PaidCompiler3582):Nonempty PaidTraceRep3582:=by
  obtain ⟨g,hg,h0,h1⟩:=actual_paid_native3582
  obtain ⟨t,ht⟩:=hc g hg
  refine ⟨⟨t,?_,?_⟩⟩
  · intro E T
    rw [ht,h0]
    rfl
  · intro E F T C raw hE hF
    rw [ht,h1 E F T C raw hE hF]
    apply decode_canon_bits
    unfold traceWord packTrace
    exact PaperI.AdviceGrant.marked_canon _

theorem canonical_trace_length3582 (C:PaperI.Native.Code)(raw:Bits)(t:Nat)
    (h:Loader.Legal .decision C): (traceWord C raw t).length=nativeTraceLen C.q raw.length t:=by
  obtain ⟨R,Z,hg,hw,_⟩:=(checkPacked_exact (unmark_mark raw)).mp (traceWord_valid C raw t h)
  rw [traceMachine_valid (Loader.serialize_exact _ _ h)] at hg hw
  rw [hw,packTrace_length hg]
  simp [nativeTraceLen,tapes,outWidth,codeQ]

def paidStdCanon3582 (dec:PaidTraceRep3582)(E D F T a:Nat):Prop:=
  canonBaseline3574 E D F (evalTerm dec.emit ![E,F,T]) a∧T=lengthCarrier T.size∧(F=0→T=0)

-- For a standard genuine passing canonical paid reply, only a remains
-- nondeterministic.  The elapsed carrier itself is forced bit-for-bit.
theorem paid_time_unique3582 (dec:PaidTraceRep3582)(E D F T a T' a':Nat)
    (h:paidStdCanon3582 dec E D F T a)(h':paidStdCanon3582 dec E D F T' a'):T=T':=by
  by_cases hf:F=0
  · exact (h.2.2 hf).trans (h'.2.2 hf).symm
  · let Z:=evalTerm dec.emit ![E,F,T]
    let Z':=evalTerm dec.emit ![E,F,T']
    have hz:Z=Z':=canon_z_unique3574 E D F Z a Z' a' h.1 h'.1
    let l:=leadActual E D
    let c:Challenge:=⟨F,0⟩
    let r:=replyActual l c Z a
    have hv:∃v:Bool,actualTerminal l c r v:=by
      rcases canonical_baseline_signed3574 E D F Z a hf h.1 with hy|hn
      · exact ⟨true,hy.1⟩
      · exact ⟨false,hn.1⟩
    obtain ⟨v,hv'⟩:=hv
    obtain ⟨C,raw,hp,hF,_⟩:=terminal_word_exact3582 _ _ _ _ hv'
    change parseMarked .decision E.bits=some C at hp
    change F.bits=mark raw at hF
    have h0:=dec.physical E F T C raw hp hF
    have h1:=dec.physical E F T' C raw hp hF
    change Z.bits=traceWord C raw T.size at h0
    change Z'.bits=traceWord C raw T'.size at h1
    rw [←hz,h0] at h1
    have he:=congrArg List.length h1
    have hc:=FairProducer.parsed_legal _ _ hp
    rw [canonical_trace_length3582 _ _ _ hc,canonical_trace_length3582 _ _ _ hc] at he
    have ht:=traceLen_inj _ _ he
    exact h.2.1.trans (by rw [ht];exact h'.2.1.symm)

#print axioms paidTraceRep_from_compiler3582
#print axioms canonical_trace_length3582
#print axioms paid_time_unique3582
end
end G3510
