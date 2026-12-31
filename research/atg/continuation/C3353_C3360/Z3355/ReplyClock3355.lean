import EconomicalClock3355
import NativeOuter2998
namespace ATG.PaperII.ReplyClock3355
open A2966 A2990 A2998
open ATG.PaperII ATG.PaperII.SaturatedSourceHull ATG.PaperII.CanonicalRecords ATG.PaperII.Loader
open PaperI.Native ATG.PaperI.Clock3355

-- The actual nativeQ receipt, not a replacement truth predicate.
theorem nativeQ_clip(E F u ch z:Word)(h:nativeQ E F u ch z=true):
    ∃r,parseReply z=some r∧u=degreeWord r.degree∧
      shortClip (F.length+1) r.elapsed r.degree=r.elapsed∧
      r.degree<r.clock.length∧r.elapsed<r.clock.length:=by
  obtain ⟨r,A,raw,hr,hu,he,hf,hv,hpol⟩:=nativeQ_sound E F u ch z h
  have hc:=hv.2.2.1
  have hlen:F.length=raw.length+1:=by rw [unmark_exact hf];simp [mark]
  have hc':checkPackedClock (F.length+1) r.elapsed r.degree r.clock=true:=by
    simpa [hlen,Nat.add_assoc] using hc
  have hp:=actual_clock_pays _ _ _ _ hc'
  exact ⟨r,hr,hu,actual_clock_to_shortClip _ _ _ _ (by omega) hc',hp.1,hp.2⟩

#print axioms nativeQ_clip
end ATG.PaperII.ReplyClock3355
