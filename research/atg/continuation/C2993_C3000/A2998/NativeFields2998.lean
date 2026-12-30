import ReverseBuilder2990
import PaperIIPCMNativeCert
import PaperIIFormedTerminalNames
namespace A2998
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.CanonicalRecords ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.PCMNativeCert
open A2966 A2990
set_option maxHeartbeats 1000000

/-- Actual old packed word and explicit unary supplied elapsed/degree.
Ignore the old alternative list-clock field of checkedRows: the original
packed clock is independently checked by checkPackedClock. -/
def rowCert (r:NativeReply):Cert :=
  ⟨unaryBits r.elapsed,unaryBits r.degree,r.trace,[]⟩

theorem checked_rows_of_trace (A:Code)(F:Word)(r:NativeReply)
    (ha:parseMarked .decision (markedCode .decision A)=some A)
    (ht:checkPackedTrace .decision (markedCode .decision A) (mark F) r.elapsed r.trace=true):
    checkedRows .decision (markedCode .decision A) (mark F) (rowCert r)=some (A,records A F r.elapsed):=by
  have hm:=traceMachine_valid ha
  have hcheck:=ht
  unfold checkPackedTrace at hcheck
  rw [unmark_mark,hm] at hcheck
  simp only [codeQ] at hcheck
  cases hu:unpackTrace .decision A.q F.length r.elapsed r.trace with
  | none=>simp [hu] at hcheck
  | some p=>
    obtain ⟨R,Z⟩:=p
    simp only [hu] at hcheck
    have hw:checkWireTrace .decision (markedCode .decision A) (mark F) r.elapsed R Z=true:=hcheck
    obtain ⟨_,cs,hdecode,hsem⟩:=(wireTrace_exact (unmark_mark F)).mp hw
    rw [hm] at hdecode hsem
    simp only [codeQ] at hdecode
    have heq:=checkRows_unique ((checkRows_exact _ _ _ _ _).mpr hsem) (records_check A F r.elapsed)
    subst cs
    simp [checkedRows,rowCert,ha,unmark_mark,tau,unaryBits,hu,hw,hdecode,Bind.bind,Option.bind]

/-- This is the G2004 field checker: literal read and exact supplied
packed rows, live strictly before the final terminal, inclusive actual
packed clock, actual sign, positive degree and preserved source Val. -/
def signedNative (E F challenge:Word)(r:NativeReply):Bool:=
  match checkedRows .decision E F (rowCert r) with
  | none=>false
  | some (C,Z)=>
    decide (0<r.elapsed ∧ 0<r.degree) &&
    checkPackedClock (F.length+1) r.elapsed r.degree r.clock &&
    ((List.range r.elapsed).all fun i=>
       (Z.getD i (initial .decision (some C) r.elapsed)).state<C.q) &&
    decide ((Z.getD r.elapsed (initial .decision (some C) r.elapsed)).state=(if r.yes then C.q else C.q+1)) &&
    (if r.yes then RawParser.verify F r.assignment else !RawParser.verify F challenge)

theorem rows_to_trace {E F:Word}{r:NativeReply}{A:Code}{Z:List Config}
    (h:checkedRows .decision E F (rowCert r)=some (A,Z)):
    checkPackedTrace .decision E F r.elapsed r.trace=true:=by
  unfold checkedRows at h
  cases he:parseMarked .decision E with
  | none=>simp [he] at h
  | some C=>
    cases hf:unmark F with
    | none=>simp [he,hf] at h
    | some raw=>
      have hh:tau (rowCert r)=r.elapsed:=by simp [tau,rowCert,unaryBits]
      rw [hh] at h
      cases hu:unpackTrace .decision C.q raw.length r.elapsed r.trace with
      | none=>simp [he,hf,hu,rowCert,Bind.bind,Option.bind] at h
      | some p=>
        obtain ⟨R,W⟩:=p
        cases hwire:checkWireTrace .decision E F r.elapsed R W
        · simp [he,hf,hu,hwire,rowCert,Bind.bind,Option.bind] at h
        · unfold checkPackedTrace
          have hm:=traceMachine_valid he
          rw [hm,hf]
          simpa only [codeQ,hu] using hwire

theorem signedNative_complete (A:Code)(F challenge:Word)(r:NativeReply)
    (ha:parseMarked .decision (markedCode .decision A)=some A)
    (h:NativeVerdict A r.degree F r.elapsed r.trace r.clock r.yes)
    (hv:(if r.yes then RawParser.verify (mark F) r.assignment else !RawParser.verify (mark F) challenge)=true):
    signedNative (markedCode .decision A) (mark F) challenge r=true:=by
  obtain ⟨⟨W,hterm⟩,htrace,hclock,hstate⟩:=h
  rw [signedNative,checked_rows_of_trace A F r ha htrace]
  have hlen:(mark F).length+1=F.length+2:=by simp [mark]
  rw [hlen,hclock]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact ⟨⟨⟨⟨⟨hterm.2.1.2.1,hterm.1⟩,trivial⟩,hterm.2.1.2.2.1⟩,hstate⟩,hv⟩

theorem packed_recode (A:Code)(E E' F:Word)(t:Nat)(z:Word)
    (h:parseMarked .decision E=some A)(h':parseMarked .decision E'=some A):
    checkPackedTrace .decision E F t z=checkPackedTrace .decision E' F t z:=
  ATG.PaperII.FormedTerminalNames.packed_same_parse A E E' F z t h h'

theorem signedNative_sound (E F challenge:Word)(r:NativeReply)
    (h:signedNative E F challenge r=true):
    ∃ A raw,parseMarked .decision E=some A ∧ unmark F=some raw ∧
    NativeVerdict A r.degree raw r.elapsed r.trace r.clock r.yes ∧
    (if r.yes then RawParser.verify F r.assignment else !RawParser.verify F challenge)=true:=by
  unfold signedNative at h
  cases hr:checkedRows .decision E F (rowCert r) with
  | none=>simp [hr] at h
  | some p=>
    obtain ⟨A,Z⟩:=p
    rw [hr] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨ht,hd⟩,hclock⟩,hlive⟩,hsign⟩,hv⟩:=h
    obtain ⟨he,raw,hf,hrows⟩:=checkedRows_sound hr
    have ht':tau (rowCert r)=r.elapsed:=by simp [tau,rowCert,unaryBits]
    rw [ht'] at hrows
    have hZ:=checkRows_unique ((checkRows_exact _ _ _ _ _).mpr hrows) (records_check A raw r.elapsed)
    subst Z
    have hlen:F.length+1=raw.length+2:=by rw [unmark_exact hf];simp [mark]
    rw [hlen] at hclock
    have hfirst:firstTerminalRows .decision A raw r.elapsed (records A raw r.elapsed):=
      ⟨hrows,ht,hlive,by rw [hsign];cases r.yes <;> simp⟩
    have hT:∃ W,Term A raw r.degree r.elapsed (records A raw r.elapsed) W:=
      (term_clock_exact A raw _ _ _).mpr ⟨hd,hfirst,packedClock_sound (by omega) ht hclock⟩
    have htrace:=rows_to_trace hr
    have he' := serialize_exact .decision A (ATG.PaperII.FairProducer.parsed_legal E A he)
    rw [packed_recode A E _ F _ _ he he',unmark_exact hf] at htrace
    exact ⟨A,raw,he,hf,⟨hT,htrace,hclock,hsign⟩,hv⟩

#print axioms checked_rows_of_trace
#print axioms rows_to_trace
#print axioms signedNative_complete
#print axioms packed_recode
#print axioms signedNative_sound
end A2998
