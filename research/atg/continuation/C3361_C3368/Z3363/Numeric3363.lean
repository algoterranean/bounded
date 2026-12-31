import Timely3363
import PaddingAlias3355
namespace ATG.PaperII.FixedReply3363
open A2966 A2990 A2998
open ATG.PaperII ATG.PaperII.SaturatedSourceHull ATG.PaperII.CanonicalRecords ATG.PaperII.Loader
open PaperI.Native ATG.CanonicalStrings ATG.BinaryPVCut
open ATG.PaperII.PaddingAlias3355

def replyNum (A:Code)(d F w:Nat):Nat :=
  match unmark F.bits with
  | none=>0
  | some raw=>decodeBits (replyWord (fixedReply A raw d w.bits))

def qNum (A:Code)(d F w z:Nat):Nat :=
  if nativeQ (markedCode .decision A) F.bits (degreeWord d) w.bits z.bits then 1 else 0

def hardNum (A:Code)(d cut F w:Nat):Nat :=
  match unmark F.bits with
  | none=>0
  | some raw=>if HardCheck A cut.bits raw w.bits d then 1 else 0

theorem replyWord_canon(r:NativeReply):Canon (replyWord r):=by
  simp [replyWord,ConePack.encode,RawParser.pairEncode,Canon,List.getLast?_append,List.getLast?_cons]

theorem replyNum_exact(A:Code)(d F w:Nat)(raw:Word)(h:unmark F.bits=some raw):
    (replyNum A d F w).bits=replyWord (fixedReply A raw d w.bits):=by
  unfold replyNum
  rw [h]
  exact decode_canon_bits _ (replyWord_canon _)

theorem numeric_Q_rebuild (A:Code)(d F w z:Nat)(hA:Legal .decision A)
    (hw:RawParser.verify F.bits w.bits=true)(h:qNum A d F w z=1):
    qNum A d F w (replyNum A d F w)=1:=by
  unfold qNum at h ⊢
  have hq:nativeQ (markedCode .decision A) F.bits (degreeWord d) w.bits z.bits=true:=by
    cases he:nativeQ (markedCode .decision A) F.bits (degreeWord d) w.bits z.bits <;> simp_all
  obtain ⟨r,C,raw,hr,hu,he,hf,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ hq
  have hbits:=unmark_exact hf
  rw [replyNum_exact _ _ _ _ _ hf,hbits]
  rw [hbits] at hw hq
  rw [actual_positive_q_fixed A raw w.bits z.bits d hA hw hq]
  rfl

theorem numeric_Hard_noQ (A:Code)(d cut F w:Nat)(hA:Legal .decision A)
    (h:hardNum A d cut F w=1):
    ∀z,qNum A d F w z=0:=by
  unfold hardNum at h
  cases hf:unmark F.bits with
  | none=>simp [hf] at h
  | some raw=>
    have hh:HardCheck A cut.bits raw w.bits d=true:=by
      cases he:HardCheck A cut.bits raw w.bits d <;> simp_all
    intro z
    unfold qNum
    rw [unmark_exact hf,((hardCheck_exact A cut.bits raw w.bits d hA).mp hh).2.2 z.bits]
    rfl

#print axioms replyWord_canon
#print axioms replyNum_exact
#print axioms numeric_Q_rebuild
#print axioms numeric_Hard_noQ
end ATG.PaperII.FixedReply3363
