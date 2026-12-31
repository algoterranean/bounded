import NativeOuter2998
namespace ATG.PaperII.FixedReply3363
open A2966 A2990 A2998
open ATG.PaperII ATG.PaperII.SaturatedSourceHull ATG.PaperII.CanonicalRecords ATG.PaperII.Loader
open PaperI.Native ATG.PaperII.SourceModel ATG.PaperII.FairProducer

def fixedTime (A:Code) (F:Word) (d:Nat):Nat :=
  boundedTime A F ((F.length+2)^d)

def fixedReply(A:Code)(F:Word)(d:Nat)(v:Word):NativeReply :=
  let t:=fixedTime A F d
  { degree:=d, elapsed:=t, trace:=traceWord A F t,
    clock:=clockWord (F.length+2) t d,
    yes:=decide (((records A F t).getD t (initial .decision (some A) t)).state=A.q),
    assignment:=v }

theorem fixedReply_degree (A:Code)(F:Word)(d:Nat)(v:Word):
    (fixedReply A F d v).degree=d:=rfl

theorem fixedReply_elapsed (A:Code)(F:Word)(d:Nat)(v:Word):
    (fixedReply A F d v).elapsed=fixedTime A F d:=rfl

theorem fixedReply_complete (A:Code)(F v ch:Word)(d t:Nat)
    (hA:Legal .decision A)(r:NativeReply)
    (hd:r.degree=d)(_ht:r.elapsed=t)
    (hV:NativeVerdict A r.degree F r.elapsed r.trace r.clock r.yes)
    (hpol:(if r.yes then RawParser.verify (mark F) v else !RawParser.verify (mark F) ch)=true):
    nativeQ (markedCode .decision A) (mark F) (degreeWord d) ch
      (replyWord (fixedReply A F d v))=true := by
  obtain ⟨W,hW⟩:=hV.1
  have hB:r.elapsed≤(F.length+2)^d:=by
    rw [←hd]
    exact ((term_clock_exact _ _ _ _ _).mp ⟨W,hW⟩).2.2
  have he:=boundedTime_exact A F ((F.length+2)^d) r.degree r.elapsed _ W hA hW hB
  have htime:fixedTime A F d=r.elapsed:=he
  have hy:(fixedReply A F d v).yes=r.yes:=by
    unfold fixedReply
    dsimp only
    rw [htime,hV.2.2.2]
    cases r.yes <;> simp
  have hD:NativeVerdict A d F (fixedReply A F d v).elapsed
      (fixedReply A F d v).trace (fixedReply A F d v).clock (fixedReply A F d v).yes:=by
    rw [hy,fixedReply_elapsed,htime]
    refine ⟨⟨W,by simpa only [hd] using hW⟩,?_,?_,hV.2.2.2⟩
    · unfold fixedReply
      dsimp only
      rw [htime]
      exact traceWord_valid A F _ hA
    · unfold fixedReply
      dsimp only
      rw [htime]
      apply clockWord_valid _ _ _ (by omega) hW.2.1.2.1
      exact hB
  have hp:(if (fixedReply A F d v).yes then
    RawParser.verify (mark F) (fixedReply A F d v).assignment
    else !RawParser.verify (mark F) ch)=true :=by
      rw [hy]
      exact hpol
  exact nativeQ_complete A F ch (fixedReply A F d v) (serialize_exact _ _ hA) hD hp

theorem actual_q_fixed (A:Code)(F ch z:Word)(d:Nat)
    (hA:Legal .decision A)
    (h:nativeQ (markedCode .decision A) (mark F) (degreeWord d) ch z=true):
    ∃ r, parseReply z=some r ∧
      nativeQ (markedCode .decision A) (mark F) (degreeWord d) ch
        (replyWord (fixedReply A F d r.assignment))=true :=by
  obtain ⟨r,C,raw,hr,hu,he,hf,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ h
  rw [serialize_exact _ _ hA] at he
  have hC: C=A := (Option.some.inj he).symm
  subst C
  rw [unmark_mark] at hf
  have hraw:raw=F := (Option.some.inj hf).symm
  subst raw
  have hd:r.degree=d:=by
    have hh:=congrArg List.length hu
    simpa [degreeWord,mark,unaryBits] using hh.symm
  refine ⟨r,hr,?_⟩
  exact fixedReply_complete A F r.assignment ch d r.elapsed hA r hd rfl hV hpol

/-- On a genuine positive challenge, the positive assignment is already
    supplied by the challenge. No hidden SAT search is needed to compute
    the canonical signed reply. -/
theorem actual_positive_q_fixed (A:Code)(F w z:Word)(d:Nat)
    (hA:Legal .decision A)(hw:RawParser.verify (mark F) w=true)
    (h:nativeQ (markedCode .decision A) (mark F) (degreeWord d) w z=true):
    nativeQ (markedCode .decision A) (mark F) (degreeWord d) w
      (replyWord (fixedReply A F d w))=true:=by
  obtain ⟨r,C,raw,hr,hu,he,hf,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ h
  rw [serialize_exact _ _ hA] at he
  have hC: C=A := (Option.some.inj he).symm
  subst C
  rw [unmark_mark] at hf
  have hraw:raw=F := (Option.some.inj hf).symm
  subst raw
  have hd:r.degree=d:=by
    have hh:=congrArg List.length hu
    simpa [degreeWord,mark,unaryBits] using hh.symm
  have hy:r.yes=true:=by
    cases h:r.yes <;> simp [h,hw] at hpol ⊢
  apply fixedReply_complete A F w w d r.elapsed hA r hd rfl hV
  simp [hy,hw]

def HardCheck (A:Code)(cut F w:Word)(d:Nat):Bool :=
  RawParser.verify (mark F) w && decide (cut.length≤F.length) &&
    !nativeQ (markedCode .decision A) (mark F) (degreeWord d) w
       (replyWord (fixedReply A F d w))

theorem hardCheck_exact (A:Code)(cut F w:Word)(d:Nat)(hA:Legal .decision A):
    HardCheck A cut F w d=true ↔
      RawParser.verify (mark F) w=true ∧ cut.length≤F.length ∧
      ∀z,nativeQ (markedCode .decision A) (mark F) (degreeWord d) w z=false:=by
  unfold HardCheck
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hw,hcut⟩,hno⟩
    refine ⟨hw,hcut,fun z=>?_⟩
    cases hz:nativeQ (markedCode .decision A) (mark F) (degreeWord d) w z
    · rfl
    · have hh:=actual_positive_q_fixed A F w z d hA hw hz
      rw [hno] at hh
      contradiction
  · rintro ⟨hw,hcut,hno⟩
    exact ⟨⟨hw,hcut⟩,hno _⟩

theorem fixedTime_le (A:Code)(F:Word)(d:Nat):
    fixedTime A F d≤(F.length+2)^d :=by
  unfold fixedTime boundedTime
  cases he:firstTerminal (step .decision (some A) F) A.q
      (initial .decision (some A) ((F.length+2)^d)) ((F.length+2)^d) with
  | none=>simp
  | some t=>
    have hb:=(firstTerminal_exact _ _ _ _ _).mp he
    simpa using hb.1

/-- A positive bounded first terminal is enough to generate the old
    packed Q, with the supplied witness. -/
theorem fixedPositive_complete(A:Code)(F w:Word)(d:Nat)
    (hA:Legal .decision A)(hd:0<d)(hw:RawParser.verify (mark F) w=true)
    (ht:0<fixedTime A F d)(hy:(fixedReply A F d w).yes=true):
    nativeQ (markedCode .decision A) (mark F) (degreeWord d) w
      (replyWord (fixedReply A F d w))=true:=by
  let t:=fixedTime A F d
  let B:=(F.length+2)^d
  have he:firstTerminal (step .decision (some A) F) A.q
      (initial .decision (some A) B) B=some t:=by
    have hdef:t=(firstTerminal (step .decision (some A) F) A.q
      (initial .decision (some A) B) B).getD 0:=rfl
    cases hh:firstTerminal (step .decision (some A) F) A.q
        (initial .decision (some A) B) B with
    | none=>simp [hh] at hdef
            have ht':0<t:=ht
            omega
    | some u=>rw [hh] at hdef
              simpa using hdef.symm
  obtain ⟨hb,hend,hlive⟩:=(firstTerminal_exact _ _ _ _ _).mp he
  have hrow:((records A F t).getD t (initial .decision (some A) t)).state = A.q:=by
    simpa [fixedReply,t] using hy
  have hpre:∀ j<t,((records A F t).getD j (initial .decision (some A) t)).state<A.q:=by
    intro j hj
    have hp:=pad_iterate .decision A F t (B-t) j (serialize_exact _ _ hA) (by omega)
    rw [show t+(B-t)=B by omega] at hp
    have hs:=congrArg Config.state hp
    change (iterate (step .decision (some A) F) (initial .decision (some A) B) j).state =
      (iterate (step .decision (some A) F) (initial .decision (some A) t) j).state at hs
    have hh:=hlive j hj
    rw [hs,iterate_chain] at hh
    unfold records
    rw [makeChain_getD_at _ _ _ _ _ (by omega)]
    exact hh
  have hTerm:∃W,Term A F d t (records A F t) W:=by
    apply (term_clock_exact _ _ _ _ _).mpr
    refine ⟨hd,⟨(checkRows_exact _ _ _ _ _).mp (records_check A F t),ht,hpre,Or.inl hrow⟩,hb⟩
  have hV:NativeVerdict A d F t (traceWord A F t) (clockWord (F.length+2) t d) true :=
    ⟨hTerm,traceWord_valid _ _ _ hA,clockWord_valid _ _ _ (by omega) ht hb,by simpa using hrow⟩
  have hV':NativeVerdict A d F (fixedReply A F d w).elapsed
      (fixedReply A F d w).trace (fixedReply A F d w).clock (fixedReply A F d w).yes:=by
    rw [hy]
    exact hV
  exact nativeQ_complete A F w (fixedReply A F d w) (serialize_exact _ _ hA) hV' (by rw [hy]; exact hw)

#print axioms fixedTime_le
#print axioms fixedPositive_complete
#print axioms actual_q_fixed
#print axioms actual_positive_q_fixed
#print axioms hardCheck_exact
#print axioms fixedReply_degree
#print axioms fixedReply_elapsed
#print axioms fixedReply_complete
end ATG.PaperII.FixedReply3363
