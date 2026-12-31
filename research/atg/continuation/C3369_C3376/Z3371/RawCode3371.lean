import Alignment3371
namespace ATG.PaperII.RawCode3371
open ATG.PaperII ATG.PaperII.Loader ATG.PaperII.FairProducer
open ATG.PaperII.FixedReply3363 ATG.PaperII.Signed3371 ATG.PaperII.Transport3371
open A2966 A2990 A2998 PaperI.Native

def rawQNum(E:Nat)(d F w z:Nat):Nat :=
  if nativeQ E.bits F.bits (degreeWord d) w.bits z.bits then 1 else 0

def rawPositiveNum(E d F:Nat):Nat :=
  match parseMarked .decision E.bits with
  | none=>0
  | some A=>positiveNum A d F

theorem rawQ_to_canon (E:Word)(A:Code)(F w z:Word)(d:Nat)
    (hA:parseMarked .decision E=some A)
    (h:nativeQ E F (degreeWord d) w z=true):
    nativeQ (markedCode .decision A) F (degreeWord d) w z=true:=by
  obtain ⟨r,C,raw,hr,hu,he,hf,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ h
  rw [hA] at he
  have hC:C=A:=(Option.some.inj he).symm
  subst C
  have hleg:=parsed_legal E A hA
  have hfm:=unmark_exact hf
  rw [hfm] at hpol
  have hc:=signedNative_complete A raw w r (serialize_exact _ _ hleg) hV hpol
  unfold nativeQ
  rw [hr,hfm]
  simp [hu,hc]

theorem numeric_rawQ_to_canon(E d F w z:Nat)(A:Code)
    (hA:parseMarked .decision E.bits=some A)
    (h:rawQNum E d F w z=1):qNum A d F w z=1:=by
  unfold rawQNum at h
  have hq:nativeQ E.bits F.bits (degreeWord d) w.bits z.bits=true:=by
    cases hh:nativeQ E.bits F.bits (degreeWord d) w.bits z.bits <;> simp_all
  unfold qNum
  rw [rawQ_to_canon E.bits A F.bits w.bits z.bits d hA hq]
  rfl

theorem raw_numeric_last_yes(E d F ch z:Nat)
    (hs:rawPositiveNum E d F=1)(hq:rawQNum E d F ch z=1):
    RawParser.verify F.bits (payloadNum z).bits=true:=by
  unfold rawPositiveNum at hs
  cases hA:parseMarked .decision E.bits with
  | none=>simp [hA] at hs
  | some A=>
    apply numeric_last_yes A d F ch z (parsed_legal E.bits A hA)
    · simpa [hA] using hs
    · exact numeric_rawQ_to_canon E d F ch z A hA hq

theorem raw_numeric_missed_positive(E d F w:Nat)(hd:0<d)
    (hw:RawParser.verify F.bits w.bits=true)(hs:rawPositiveNum E d F=0):
    ∀z,rawQNum E d F w z=0:=by
  intro z
  unfold rawQNum
  cases he:nativeQ E.bits F.bits (degreeWord d) w.bits z.bits with
  | false=>rfl
  | true=>
    obtain ⟨r,A,raw,hr,hu,hA,hf,hV,hp⟩:=nativeQ_sound _ _ _ _ _ he
    have hcanon:=rawQ_to_canon E.bits A F.bits w.bits z.bits d hA he
    have hc:qNum A d F w z=1:=by simp [qNum,hcanon]
    unfold rawPositiveNum at hs
    rw [hA] at hs
    have hn:=numeric_missed_positive A d F w (parsed_legal E.bits A hA) hd hw hs z
    omega

/-- The fixed-exterior-degree actual raw code may be a parameter of the
    true-open identity (not a pre-chosen standard code). -/
theorem raw_numeric_aligned_zero_noQ(F p w x E:Nat)(d:Nat)
    (hd:0<d)(hf:legalFormulaNum F=true)
    (hn:(body p.bits).length≤(body x.bits).length)
    (hw:(body x.bits).length≤legalWidthNum F)
    (hV:RawParser.verify (queryNum F p).bits w.bits=true)
    (hguess:body x.bits=body p.bits++
      List.replicate ((body x.bits).length-(body p.bits).length) true)
    (hbad:(body w.bits).take (body x.bits).length≠body x.bits)
    (hno:rawPositiveNum E d (queryNum F (queriedChildNum x ((body p.bits).length+zeroIndexNum p w x)))=0):
    ∀z,rawQNum E d (queryNum F (queriedChildNum x ((body p.bits).length+zeroIndexNum p w x))) w z=0:=by
  have hbad':(body w.bits).take (body x.bits).length≠
      body p.bits++List.replicate ((body x.bits).length-(body p.bits).length) true:=by
    rw [←hguess]
    exact hbad
  have hi:=numeric_zeroIndex_bound F p w x hf hn hw hV hbad'
  have ha:=childNum_aligned p w x hguess hi
  unfold legalFormulaNum at hf
  cases he:RawParser.parse F.bits with
  | none=>simp [he] at hf
  | some f=>
    have hw':(body x.bits).length≤formulaWidth f:=by simpa [legalWidthNum,he] using hw
    have hchild:=numeric_zeroChild F p w x f he hn hw' hV hbad'
    rw [ha] at hchild
    exact raw_numeric_missed_positive E d _ w hd hchild hno

#print axioms rawQ_to_canon
#print axioms numeric_rawQ_to_canon
#print axioms raw_numeric_last_yes
#print axioms raw_numeric_missed_positive
#print axioms raw_numeric_aligned_zero_noQ
end ATG.PaperII.RawCode3371
