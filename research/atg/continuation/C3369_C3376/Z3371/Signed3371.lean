import Numeric3363
namespace ATG.PaperII.Signed3371
open A2966 A2990 A2998
open ATG.PaperII ATG.PaperII.SaturatedSourceHull ATG.PaperII.CanonicalRecords ATG.PaperII.Loader
open ATG.PaperII.FixedReply3363
open PaperI.Native ATG.CanonicalStrings ATG.BinaryPVCut

/-- Every accepted old signed Q has the SAME terminal sign as the
canonical fixed exterior-degree bounded simulation, even if its
provided witness is not the challenge. -/
theorem accepted_fixed_sign(A:Code)(F ch z v:Word)(d:Nat)
    (hA:Legal .decision A)
    (h:nativeQ (markedCode .decision A) (mark F) (degreeWord d) ch z=true):
    ∃r, parseReply z=some r ∧ r.yes=(fixedReply A F d v).yes ∧
      (r.yes=true→RawParser.verify (mark F) r.assignment=true):=by
  obtain ⟨r,C,raw,hr,hu,he,hf,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ h
  rw [serialize_exact _ _ hA] at he
  have hC:C=A:=(Option.some.inj he).symm
  subst C
  rw [unmark_mark] at hf
  have hraw:raw=F:=(Option.some.inj hf).symm
  subst raw
  have hd:r.degree=d:=by
    have hh:=congrArg List.length hu
    simpa [degreeWord,mark,unaryBits] using hh.symm
  obtain ⟨W,hW⟩:=hV.1
  have hB:r.elapsed≤(F.length+2)^d:=by
    rw [←hd]
    exact ((term_clock_exact _ _ _ _ _).mp ⟨W,hW⟩).2.2
  have htime:fixedTime A F d=r.elapsed:=
    boundedTime_exact A F ((F.length+2)^d) r.degree r.elapsed _ W hA hW hB
  have hy:(fixedReply A F d v).yes=r.yes:=by
    unfold fixedReply
    dsimp only
    rw [htime,hV.2.2.2]
    cases r.yes <;> simp
  exact ⟨r,hr,hy.symm,fun hs=>by simpa [hs] using hpol⟩

/-- The fixed cap is not a false-YES witness finder. A positive
signed receipt, if one is supplied, physically contains a Val witness. -/
theorem accepted_positive_payload(A:Code)(F ch z:Word)(d:Nat)
    (hA:Legal .decision A)(hs:(fixedReply A F d []).yes=true)
    (h:nativeQ (markedCode .decision A) (mark F) (degreeWord d) ch z=true):
    ∃r,parseReply z=some r ∧ RawParser.verify (mark F) r.assignment=true:=by
  obtain ⟨r,hr,hy,hv⟩:=accepted_fixed_sign A F ch z [] d hA h
  exact ⟨r,hr,hv (hy.trans hs)⟩

def positiveNum(A:Code)(d F:Nat):Nat:=
  match unmark F.bits with
  | none=>0
  | some raw=>if 0<fixedTime A raw d ∧ (fixedReply A raw d []).yes=true then 1 else 0

def payloadNum(z:Nat):Nat:=
  match parseReply z.bits with
  | none=>0
  | some r=>decodeBits r.assignment

theorem fixedReply_sign_independent(A:Code)(F v w:Word)(d:Nat):
    (fixedReply A F d v).yes=(fixedReply A F d w).yes:=rfl

theorem val_canon(F w:Word)(h:RawParser.verify F w=true):Canon w:=by
  obtain ⟨a,ha,_,_,_⟩:=(RawParser.verify_iff _ _).mp h
  rw [←ha]
  simp [Canon,List.getLast?_append]

theorem numeric_payload_exact (z:Nat)(r:NativeReply)(hr:parseReply z.bits=some r)
    (h:Canon r.assignment):
    (payloadNum z).bits=r.assignment:=by
  unfold payloadNum
  rw [hr]
  exact decode_canon_bits _ h

/-- Standard-open numeric identity: on a timely positive simulation,
    any supplied valid signed receipt has an actual accepted Val payload.
    D (if assumed) supplies the receipt existentially, not the simulator. -/
theorem numeric_last_yes(A:Code)(d F ch z:Nat)(hA:Legal .decision A)
    (hs:positiveNum A d F=1)(hq:qNum A d F ch z=1):
    RawParser.verify F.bits (payloadNum z).bits=true:=by
  unfold qNum at hq
  have h:nativeQ (markedCode .decision A) F.bits (degreeWord d) ch.bits z.bits=true:=by
    cases hh:nativeQ (markedCode .decision A) F.bits (degreeWord d) ch.bits z.bits <;> simp_all
  obtain ⟨r,C,raw,hr,hu,he,hf,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ h
  have hpos: (fixedReply A raw d []).yes=true:=by
    unfold positiveNum at hs
    rw [hf] at hs
    by_cases hh:0<fixedTime A raw d ∧ (fixedReply A raw d []).yes=true
    · exact hh.2
    · simp [hh] at hs
  have hb:=unmark_exact hf
  rw [hb] at h
  obtain ⟨r',hr',hv⟩:=accepted_positive_payload A raw ch.bits z.bits d hA hpos h
  rw [←hb] at hv
  rw [numeric_payload_exact z r' hr' (val_canon _ _ hv)]
  exact hv

/-- A timely NO or timeout (numeric positive bit 0) on a supplied
valid positive challenge rules out every original physical Q reply. -/
theorem numeric_missed_positive(A:Code)(d F w:Nat)(hA:Legal .decision A)
    (hd:0<d)(hw:RawParser.verify F.bits w.bits=true)
    (hs:positiveNum A d F=0):∀z,qNum A d F w z=0:=by
  intro z
  unfold qNum
  cases hh:nativeQ (markedCode .decision A) F.bits (degreeWord d) w.bits z.bits
  · rfl
  · obtain ⟨r,C,raw,hr,hu,he,hf,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ hh
    have hb:=unmark_exact hf
    rw [hb] at hw hh
    have hc:=actual_positive_q_fixed A raw w.bits z.bits d hA hw hh
    obtain ⟨ht,hy⟩:=fixedPositive_sound A raw w.bits d hw hc
    have hy':(fixedReply A raw d []).yes=true:=(fixedReply_sign_independent A raw [] w.bits d).trans hy
    unfold positiveNum at hs
    rw [hf] at hs
    simp [ht,hy'] at hs

#print axioms accepted_fixed_sign
#print axioms accepted_positive_payload
#print axioms fixedReply_sign_independent
#print axioms val_canon
#print axioms numeric_payload_exact
#print axioms numeric_last_yes
#print axioms numeric_missed_positive
end ATG.PaperII.Signed3371
