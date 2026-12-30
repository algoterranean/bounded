import NativeConflict2449

namespace ATG.PaperII.BatchNativeConflict2449
open BatchModel (Raw Checker Recipe val GlobalSafety Unbounded Pack Row PackClosure ValidPack HullSAT
  residual negativeRaws liftPack negative_conflict)
open BatchRuntime2443 (nativeChecker)
open PCMEnum (Routine)

theorem native_mask_correct (r0 : Routine) (recipes : Nat → Recipe Raw)
    (safe : GlobalSafety (nativeChecker r0) PCMClockedChecker.H)
    (coverage : CoversTriples recipes) (U : Large Nat) (uu : Unbounded U)
    (L : Nat → List Raw) (p : Nat → Pack) (r : Nat → Row)
    (cl : PackClosure U recipes p r)
    (hp : U.mem (fun m => ValidPack (nativeChecker r0) m (L m) (p m)))
    (hr : U.mem (fun m => r m ∈ (p m).rows)) :
    HullSAT U recipes (fun m => (r m).raw) ↔ U.mem (fun m => (r m).bit = true) := by
  constructor
  · rintro ⟨W,rW,hW⟩
    have hsplit : U.mem (fun m => (r m).bit = true ∨ ¬ (r m).bit = true) :=
      U.mono (fun m _ => Classical.em _) U.whole
    rcases U.split hsplit with hb | hb
    · exact hb
    · exfalso
      have hall := U.inter (U.inter hp hr) (U.inter hb hW)
      have hc : U.mem (fun m=> nativeChecker r0 m (residual (negativeRaws (p m))) (p m).receipt = true) := U.mono
        (fun m hm => (negative_conflict (nativeChecker r0) m (L m) (p m) hm.1.1 (r m) hm.1.2
          (by cases hb0 : (r m).bit <;> simp_all) hm.2.2).1) hall
      have hv : U.mem (fun m=> val (residual (negativeRaws (p m))) (liftPack (p m) (r m).raw (W m)) = true) := U.mono
        (fun m hm => (negative_conflict (nativeChecker r0) m (L m) (p m) hm.1.1 (r m) hm.1.2
          (by cases hb0 : (r m).bit <;> simp_all) hm.2.2).2) hall
      exact native_represented_safety r0 recipes safe coverage U uu _ _ _ cl.residual cl.receipt (cl.lift W rW) hc hv
  · intro hb
    refine ⟨_,cl.witness,?_⟩
    exact U.mono (fun m hm => hm.1.1.2.2.1 _ hm.1.2 hm.2) (U.inter (U.inter hp hr) hb)

#print axioms native_mask_correct
end ATG.PaperII.BatchNativeConflict2449
