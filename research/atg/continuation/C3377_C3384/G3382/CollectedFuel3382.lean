import FixedReply3363
namespace ATG.PaperII.CollectedFuel3382
open A2966 A2990 A2998
open ATG.PaperII ATG.PaperII.SaturatedSourceHull ATG.PaperII.CanonicalRecords ATG.PaperII.Loader
open PaperI.Native ATG.PaperII.SourceModel ATG.PaperII.FairProducer
open ATG.PaperII.ConePack

theorem parseElapsedBound (z:Word)(r:NativeReply)(h:parseReply z=some r):
    r.elapsed≤z.length := by
  unfold parseReply at h
  split at h
  · rename_i t d b tr cl a he
    split at h
    · cases h
      change t.length≤z.length
      have hz:=decode_sound z _ he
      have hlen:=congrArg List.length hz
      rw [encode_exact] at hlen
      simp at hlen
      omega
    · simp at h
  · simp at h

def fuelSign (A:Code)(F:Word)(B:Nat):Bool :=
  let t:=boundedTime A F B
  decide (t>0 && ((records A F t).getD t (initial .decision (some A) t)).state=A.q)

theorem suppliedFuel (A:Code)(F ch z:Word)(d B:Nat)
    (hA:Legal .decision A)(hz:z.length≤B)
    (h:nativeQ (markedCode .decision A) (mark F) (degreeWord d) ch z=true):
    ∃ r,parseReply z=some r ∧ boundedTime A F B=r.elapsed ∧
      fuelSign A F B=r.yes ∧
      (if r.yes then RawParser.verify (mark F) r.assignment else !RawParser.verify (mark F) ch)=true :=by
  obtain ⟨r,C,raw,hr,hu,he,hf,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ h
  rw [serialize_exact _ _ hA] at he
  have hC:C=A:=(Option.some.inj he).symm
  subst C
  rw [unmark_mark] at hf
  have hraw:raw=F:=(Option.some.inj hf).symm
  subst raw
  obtain ⟨W,hW⟩:=hV.1
  have hB:=Nat.le_trans (parseElapsedBound z r hr) hz
  have ht:=boundedTime_exact A F B r.degree r.elapsed _ W hA hW hB
  refine ⟨r,hr,ht,?_,hpol⟩
  unfold fuelSign
  dsimp only
  rw [ht,hV.2.2.2]
  have hpos:0<r.elapsed:=hV.1.elim (fun _ hw=>hw.2.1.2.1)
  cases r.yes <;> simp [hpos]

theorem collectedSignCorrect (A:Code)(F:Word)(d B:Nat)(hA:Legal .decision A)
    (h:∀ch,∃z,z.length≤B∧nativeQ (markedCode .decision A) (mark F) (degreeWord d) ch z=true):
    fuelSign A F B=true ↔ ∃w,RawParser.verify (mark F) w=true :=by
  constructor
  · intro hy
    obtain ⟨z,hz,hq⟩:=h []
    obtain ⟨r,hr,ht,hs,hpol⟩:=suppliedFuel A F [] z d B hA hz hq
    have hry:r.yes=true:=hs.symm.trans hy
    exact ⟨r.assignment,by simpa [hry] using hpol⟩
  · rintro ⟨w,hw⟩
    obtain ⟨z,hz,hq⟩:=h w
    obtain ⟨r,hr,ht,hs,hpol⟩:=suppliedFuel A F w z d B hA hz hq
    cases hry:r.yes
    · simp [hry,hw] at hpol
    · exact hs.trans hry

#print axioms parseElapsedBound
#print axioms suppliedFuel
#print axioms collectedSignCorrect
end ATG.PaperII.CollectedFuel3382
