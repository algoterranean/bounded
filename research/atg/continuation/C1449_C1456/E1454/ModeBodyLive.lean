import ModeBodyLink
/-! Actual earlier-live property for both mode-selected body blocks and
their physical mode probe. -/
namespace ATG.PaperII.ModeBodyLive1454
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.RowPadNative1333 (widenPad)
open ATG.PaperII.ModeBodyLink1454 (initialC raw pair)

theorem pair_live (mir:Bool) (H:Code) (T i j:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T) (ho:(widthHeader (H.q+2)).length≤i) (hj:j<ExtendBodyLink1446.elapsed H):
    (iterate (step .search (some (pair mir)) (raw H)) (shiftConfig (if widenPad H.q then 18 else 0) (initialC mir H T)) j).state<36:=by
  have hh:H.q+2≤(raw H).length+1:=by simp [raw,widthHeader]
  have hl:∀ k<ExtendBodyLink1446.elapsed H,(iterate (step .search (some (ExtendBodyLink1446.code mir (widenPad H.q))) (raw H)) (initialC mir H T) k).state<18:=fun k hk=>BodyLive1454.live mir H T k hH hT hk
  cases hm:widenPad H.q
  · rw [hm] at hl
    rw [show shiftConfig (if false=true then 18 else 0) (initialC mir H T)=initialC mir H T by simp [shiftConfig]]
    have hi:Inv .search (some (ExtendBodyLink1446.code mir false)) (raw H) T i (initialC mir H T):=by unfold initialC;rw [hm];exact ModeBodyLink1454.ready_body mir false _ T _ _ i _ hh ho
    unfold pair
    rw [prefix_iter _ _ _ _ _ _ T i _ (ExtendBodyLink1446.legal _ _) hi (by unfold initialC;rw [ExtendWidth1446.state_of];change 0<18;decide) (fun k hk=>hl k (by omega))]
    have hs:=hl j hj
    change (iterate _ _ j).state<(ExtendBodyLink1446.code mir false).q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<18 at hs
    omega
  · rw [hm] at hl
    have hi:Inv .search (some (ExtendBodyLink1446.code mir true)) (raw H) T i (initialC mir H T):=by unfold initialC;rw [hm];exact ModeBodyLink1454.ready_body mir true _ T _ _ i _ hh ho
    change (iterate (step .search (some (branchCode (ExtendBodyLink1446.code mir false) (ExtendBodyLink1446.code mir true) 18 19)) (raw H)) (shiftConfig (ExtendBodyLink1446.code mir false).q (initialC mir H T)) j).state<36
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ExtendBodyLink1446.legal _ _) (ExtendBodyLink1446.legal _ _) hi]
    have hs:=hl j hj
    change 18+(iterate (step .search (some (ExtendBodyLink1446.code mir true)) (raw H)) (initialC mir H T) j).state<36
    omega

theorem live (mir:Bool) (H:Code) (T i j:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T) (ho:(widthHeader (H.q+2)).length≤i) (hj:j<ModeBodyLink1454.elapsed H):
    (iterate (step .search (some (ModeBodyLink1454.code mir)) (raw H)) (ModeProbe1454.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))) j).state<38:=by
  have hh:H.q+2≤(raw H).length+1:=by simp [raw,widthHeader]
  have ht:1≤T:=by change width H.q+12+1≤T at hT;omega
  by_cases h:j<2
  · change (iterate (step .search (some (branchCode (ModeProbe1454.code mir) (pair mir) 0 18)) (raw H)) (ModeProbe1454.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))) j).state<38
    rw [prefix_iter _ _ _ _ _ _ T i _ (ModeProbe1454.legal _) (ModeBodyLink1454.ready_probe mir _ _ T _ _ i _ hh ho) (by rw [ModeProbe1454.state_of];change 0<2;decide)
      (fun k hk=>ModeProbe1454.live mir _ _ T _ _ k _ hh (by omega))]
    have hs:=ModeProbe1454.live mir (widenPad H.q) (raw H) T (H.q+2) (width H.q) j (widthHeader (H.q+2)) hh h
    change (iterate _ _ j).state<(ModeProbe1454.code mir).q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<2 at hs
    omega
  · let k:=j-2
    have hk:k<ExtendBodyLink1446.elapsed H:=by dsimp [k,ModeBodyLink1454.elapsed] at *;omega
    rw [show j=2+k by dsimp [k];omega,iterate_add,ModeBodyLink1454.dispatch mir _ _ T _ _ i _ ht hh ho]
    change (iterate (step .search (some (branchCode (ModeProbe1454.code mir) (pair mir) 0 18)) (raw H))
      (shiftConfig (ModeProbe1454.code mir).q (shiftConfig (if widenPad H.q then 18 else 0) (initialC mir H T))) k).state<38
    have hr:Inv .search (some (pair mir)) (raw H) T i (shiftConfig (if widenPad H.q then 18 else 0) (initialC mir H T)):=ModeBodyLink1454.ready_pair mir (widenPad H.q) (raw H) T (H.q+2) (width H.q) i (widthHeader (H.q+2)) hh ho
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ModeProbe1454.legal _) (ModeBodyLink1454.pair_legal mir) hr]
    have hs:=pair_live mir H T i k hH hT ho hk
    change 2+(iterate (step .search (some (pair mir)) (raw H)) (shiftConfig (if widenPad H.q then 18 else 0) (initialC mir H T)) k).state<38
    omega

#print axioms pair_live
#print axioms live
end ATG.PaperII.ModeBodyLive1454
