import WidenBodyFull
/-! Strict preterminal path of full true-origin actual old-body source,
needed for subsequent physical flag-row append continuation. -/
namespace ATG.PaperII.FullBodyLive1454
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)
open ATG.PaperII.RowPadNative1333 (widenPad)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.ModeBodyLink1454 (raw)
open ATG.PaperII.BodyDispatchLink1454 (orientations startC)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem orientations_live (mir:Bool) (H:Code) (T i j:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T) (ho:(widthHeader (H.q+2)).length≤i) (hj:j<ModeBodyLink1454.elapsed H):
    (iterate (step .search (some orientations) (raw H)) (shiftConfig (if mir then 38 else 0) (startC mir H T)) j).state<76:=by
  have hh:H.q+2≤(raw H).length+1:=by simp [raw,widthHeader]
  cases mir
  · rw [show shiftConfig (if false=true then 38 else 0) (startC false H T)=startC false H T by simp [shiftConfig]]
    change (iterate (step .search (some (branchCode (ModeBodyLink1454.code false) (ModeBodyLink1454.code true) 38 39)) (raw H)) (startC false H T) j).state<76
    have hi:Inv .search (some (ModeBodyLink1454.code false)) (raw H) T i (startC false H T):=BodyDispatchLink1454.ready_mode false _ _ T _ _ i _ hh ho
    rw [prefix_iter _ _ _ _ _ _ T i _ (ModeBodyLink1454.legal _) hi (by unfold startC;rw [ModeProbe1454.state_of];change 0<38;decide)
      (fun k hk=>ModeBodyLive1454.live false H T i k hH hT ho (by omega))]
    have hs:=ModeBodyLive1454.live false H T i j hH hT ho hj
    change (iterate (step .search (some (ModeBodyLink1454.code false)) (raw H)) (startC false H T) j).state<(ModeBodyLink1454.code false).q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<38 at hs
    omega
  · change (iterate (step .search (some (branchCode (ModeBodyLink1454.code false) (ModeBodyLink1454.code true) 38 39)) (raw H))
      (shiftConfig (ModeBodyLink1454.code false).q (startC true H T)) j).state<76
    have hi:Inv .search (some (ModeBodyLink1454.code true)) (raw H) T i (startC true H T):=BodyDispatchLink1454.ready_mode true _ _ T _ _ i _ hh ho
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ModeBodyLink1454.legal _) (ModeBodyLink1454.legal _) hi]
    have hs:=ModeBodyLive1454.live true H T i j hH hT ho hj
    change 38+(iterate (step .search (some (ModeBodyLink1454.code true)) (raw H)) (startC true H T) j).state<76
    change (iterate (step .search (some (ModeBodyLink1454.code true)) (raw H)) (startC true H T) j).state<38 at hs
    omega

theorem dispatch_live (mir:Bool) (H:Code) (T i j:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T) (ho:(widthHeader (H.q+2)).length≤i) (hj:j<BodyDispatchLink1454.elapsed H):
    (iterate (step .search (some BodyDispatchLink1454.code) (raw H)) (BodyOrientation1454.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))) j).state<81:=by
  have hh:H.q+2≤(raw H).length+1:=by simp [raw,widthHeader]
  have hw:=BodyOrientation1454.width_two H.q hH.1
  have ht:2≤T:=by change width H.q+12+1≤T at hT;omega
  by_cases h:j<4
  · change (iterate (step .search (some (branchCode BodyOrientation1454.code orientations 0 38)) (raw H)) (BodyOrientation1454.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))) j).state<81
    rw [prefix_iter _ _ _ _ _ _ T i _ BodyOrientation1454.legal (BodyDispatchLink1454.ready_dispatch mir _ _ T _ _ i _ hh ho) (by rw [BodyOrientation1454.state_of];decide)
      (fun k hk=>BodyOrientation1454.live mir _ _ T _ _ k _ hw ht hh (by omega))]
    have hs:=BodyOrientation1454.live mir (widenPad H.q) (raw H) T (H.q+2) (width H.q) j (widthHeader (H.q+2)) hw ht hh h
    change (iterate _ _ j).state<BodyOrientation1454.code.q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<5 at hs
    omega
  · let k:=j-4
    have hk:k<ModeBodyLink1454.elapsed H:=by dsimp [k,BodyDispatchLink1454.elapsed] at *;omega
    rw [show j=4+k by dsimp [k];omega,iterate_add,BodyDispatchLink1454.dispatch mir _ _ T _ _ i _ hw ht hh ho]
    change (iterate (step .search (some (branchCode BodyOrientation1454.code orientations 0 38)) (raw H))
      (shiftConfig BodyOrientation1454.code.q (shiftConfig (if mir then 38 else 0) (startC mir H T))) k).state<81
    have hr:Inv .search (some orientations) (raw H) T i (shiftConfig (if mir then 38 else 0) (startC mir H T)):=BodyDispatchLink1454.ready_orientations mir _ _ T _ _ i _ hh ho
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ BodyOrientation1454.legal BodyDispatchLink1454.orientations_legal hr]
    have hs:=orientations_live mir H T i k hH hT ho hk
    change 5+(iterate (step .search (some orientations) (raw H)) (shiftConfig (if mir then 38 else 0) (startC mir H T)) k).state<81
    omega

theorem live (H:Code) (T j:Nat) (hH:Legal .search H) (hT:H.q+2≤T) (hT':rowWidth .search H.q+1≤T) (hj:j<WidenBodyFull1454.elapsed H):
    (iterate (step .search (some WidenBodyFull1454.code) (raw H)) (initial .search (some WidenBodyFull1454.code) T) j).state<171:=by
  let A:=WidenHeaderLink1438.code
  let c:=initial .search (some A) T
  by_cases h:j<WidenHeaderLink1438.elapsed H.q
  · have nonempty (B:Code) (hb:Legal .search B):B.rows.isEmpty=false:=by
      have hn:0<B.rows.length:=by rw [hb.2.1,search_scans];have h:=hb.1;omega
      cases he:B.rows with
      | nil=>simp [he] at hn
      | cons r rs=>rfl
    have hc:initial .search (some WidenBodyFull1454.code) T=c:=by simp [c,initial,nonempty _ WidenBodyFull1454.legal,nonempty A WidenHeaderLink1438.legal]
    rw [hc]
    change (iterate (step .search (some (branchCode A BodyDispatchLink1454.code 0 82)) (raw H)) c j).state<171
    have hi:Inv .search (some A) (raw H) T 0 c:=initial_inv _ _ _ _
    have hl:∀ k<j,(iterate (step .search (some A) (raw H)) c k).state<A.q:=fun k hk=>HeaderLive1438.live (bodyBits .search H.q H.rows) H.q T k hH.1 hT (by omega)
    rw [prefix_iter A BodyDispatchLink1454.code (raw H) c 0 82 T 0 j WidenHeaderLink1438.legal hi (by change 0<90;decide) hl]
    have hs:=HeaderLive1438.live (bodyBits .search H.q H.rows) H.q T j hH.1 hT h
    change (iterate (step .search (some A) (raw H)) c j).state<A.q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<90 at hs
    omega
  · let k:=j-WidenHeaderLink1438.elapsed H.q
    have hk:k<BodyDispatchLink1454.elapsed H:=by dsimp [k,WidenBodyFull1454.elapsed] at *;omega
    rw [show j=WidenHeaderLink1438.elapsed H.q+k by dsimp [k];omega,iterate_add,WidenBodyFull1454.linked_prefix H T hH hT]
    change (iterate (step .search (some (branchCode WidenHeaderLink1438.code BodyDispatchLink1454.code 0 82)) (raw H))
      (shiftConfig WidenHeaderLink1438.code.q (WidenBodyFull1454.data H T)) k).state<171
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ WidenHeaderLink1438.legal BodyDispatchLink1454.legal (WidenBodyFull1454.ready_inv H T)]
    have hs:=dispatch_live (WidenBodyFull1454.mir H) H T (WidenHeaderLink1438.elapsed H.q) k hH hT' (WidenBodyFull1454.output_le_time H.q) hk
    change (iterate (step .search (some BodyDispatchLink1454.code) (raw H)) (WidenBodyFull1454.data H T) k).state<81 at hs
    change 90+(iterate (step .search (some BodyDispatchLink1454.code) (raw H)) (WidenBodyFull1454.data H T) k).state<171
    omega

theorem first (H:Code) (T B:Nat) (hH:Legal .search H) (hT:H.q+2≤T) (hT':rowWidth .search H.q+1≤T) (hB:WidenBodyFull1454.elapsed H≤B):
    firstTerminal (step .search (some WidenBodyFull1454.code) (raw H)) WidenBodyFull1454.code.q (initial .search (some WidenBodyFull1454.code) T) B=some (WidenBodyFull1454.elapsed H):=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨hB,?_,fun j hj=>live H T j hH hT hT' hj⟩
  rw [WidenBodyFull1454.run H T hH hT hT']
  change 171≤168+(AuxRowPad1446.cfg (WidenBodyFull1454.mir H) (widenPad H.q) T (rowWidth .search H.q) 3 ((raw H).length+1) 1 (ModeBodyLink1454.emit H)).state
  rw [BodyLive1454.state_of];decide

#print axioms live
#print axioms first
end ATG.PaperII.FullBodyLive1454
