import ModeBodyLive
/-! One fixed actual body source: first probe physical orientation,
then probe stored mode, then execute the matching width/body table. -/
namespace ATG.PaperII.BodyDispatchLink1454
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (branch_legal suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.RowPadNative1333 (widenPad)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.ModeBodyLink1454 (raw finalC)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

def orientations:Code:=branchCode (ModeBodyLink1454.code false) (ModeBodyLink1454.code true) 38 39

def code:Code:=branchCode BodyOrientation1454.code orientations 0 38

theorem orientations_legal:Legal .search orientations:=branch_legal _ _ _ _ (ModeBodyLink1454.legal _) (ModeBodyLink1454.legal _) (by decide) (by decide)

theorem legal:Legal .search code:=branch_legal _ _ _ _ BodyOrientation1454.legal orientations_legal (by decide) (by decide)

theorem ready_dispatch (mir pad:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some BodyOrientation1454.code) F T i (BodyOrientation1454.C mir pad T 0 h 0 w o):=by
  rw [BodyOrientation1454.ready_ext]
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ExtendBodyLink1446.ready_ext mir pad F T h w i o hh ho
  exact ⟨by rw [ExtendWidth1446.state_of];exact Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

theorem ready_mode (mir pad:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (ModeBodyLink1454.code mir)) F T i (ModeProbe1454.C mir pad T 0 h 0 w o):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ModeBodyLink1454.ready_probe mir pad F T h w i o hh ho
  exact ⟨by rw [ModeProbe1454.state_of];exact Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

theorem ready_orientations (mir pad:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some orientations) F T i (shiftConfig (if mir then 38 else 0) (ModeProbe1454.C mir pad T 0 h 0 w o)):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ready_mode mir pad F T h w i o hh ho
  refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
  change (if mir then 38 else 0)+(ModeProbe1454.C mir pad T 0 h 0 w o).state≤77
  rw [ModeProbe1454.state_of];cases mir <;> decide

theorem dispatch (mir pad:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hw:2≤w) (hT:2≤T) (hh:h≤F.length+1) (ho:o.length≤i):
    iterate (step .search (some code) F) (BodyOrientation1454.C mir pad T 0 h 0 w o) 4=
      shiftConfig 5 (shiftConfig (if mir then 38 else 0) (ModeProbe1454.C mir pad T 0 h 0 w o)):=by
  unfold code
  rw [prefix_iter _ _ _ _ _ _ T i _ BodyOrientation1454.legal (ready_dispatch mir pad F T h w i o hh ho) (by rw [BodyOrientation1454.state_of];decide)
    (fun j hj=>BodyOrientation1454.live mir pad F T h w j o hw hT hh hj),BodyOrientation1454.run mir pad F T h w o hw hT hh]
  rw [ModeProbe1454.ready_orient]
  cases mir <;> rfl

def startC (mir:Bool) (H:Code) (T:Nat):Config:=ModeProbe1454.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))

theorem orientations_run (mir:Bool) (H:Code) (T i:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T) (ho:(widthHeader (H.q+2)).length≤i):
    iterate (step .search (some orientations) (raw H)) (shiftConfig (if mir then 38 else 0) (startC mir H T)) (ModeBodyLink1454.elapsed H)=
      shiftConfig 73 (finalC mir H T):=by
  have hh:H.q+2≤(raw H).length+1:=by simp [raw,widthHeader]
  cases mir
  · rw [show shiftConfig (if false=true then 38 else 0) (startC false H T)=startC false H T by simp [shiftConfig]]
    change iterate (step .search (some (branchCode (ModeBodyLink1454.code false) (ModeBodyLink1454.code true) 38 39)) (raw H)) (startC false H T) (ModeBodyLink1454.elapsed H)=_
    have hi:Inv .search (some (ModeBodyLink1454.code false)) (raw H) T i (startC false H T):=ready_mode false _ _ T _ _ i _ hh ho
    rw [prefix_iter _ _ _ _ _ _ T i _ (ModeBodyLink1454.legal _) hi (by unfold startC;rw [ModeProbe1454.state_of];change 0<38;decide)
      (fun j hj=>ModeBodyLive1454.live false H T i j hH hT ho hj)]
    unfold startC
    rw [ModeBodyLink1454.run false H T i hH hT ho]
    simp [branchCfg,ATG.PaperII.Comparator.branchDest,shiftConfig,ModeBodyLink1454.code,ModeBodyLink1454.pair,ModeProbe1454.code,ExtendBodyLink1446.code,ExtendWidth1446.code,AuxRowPad1446.code,branchCode,finalC,BodyLive1454.state_of]
  · change iterate (step .search (some (branchCode (ModeBodyLink1454.code false) (ModeBodyLink1454.code true) 38 39)) (raw H))
      (shiftConfig (ModeBodyLink1454.code false).q (startC true H T)) (ModeBodyLink1454.elapsed H)=_
    have hi:Inv .search (some (ModeBodyLink1454.code true)) (raw H) T i (startC true H T):=ready_mode true _ _ T _ _ i _ hh ho
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ModeBodyLink1454.legal _) (ModeBodyLink1454.legal _) hi]
    unfold startC
    rw [ModeBodyLink1454.run true H T i hH hT ho]
    simp [shiftConfig,ModeBodyLink1454.code,ModeBodyLink1454.pair,ModeProbe1454.code,ExtendBodyLink1446.code,ExtendWidth1446.code,AuxRowPad1446.code,branchCode] <;> omega

def elapsed (H:Code):Nat:=4+ModeBodyLink1454.elapsed H

theorem run (mir:Bool) (H:Code) (T i:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T) (ho:(widthHeader (H.q+2)).length≤i):
    iterate (step .search (some code) (raw H)) (BodyOrientation1454.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))) (elapsed H)=shiftConfig 78 (finalC mir H T):=by
  have hh:H.q+2≤(raw H).length+1:=by simp [raw,widthHeader]
  have hw:=BodyOrientation1454.width_two H.q hH.1
  have ht:2≤T:=by change width H.q+12+1≤T at hT;omega
  rw [elapsed,iterate_add,dispatch mir _ _ T _ _ i _ hw ht hh ho]
  change iterate (step .search (some (branchCode BodyOrientation1454.code orientations 0 38)) (raw H))
    (shiftConfig BodyOrientation1454.code.q (shiftConfig (if mir then 38 else 0) (startC mir H T))) (ModeBodyLink1454.elapsed H)=_
  have hr:Inv .search (some orientations) (raw H) T i (shiftConfig (if mir then 38 else 0) (startC mir H T)):=ready_orientations mir _ _ T _ _ i _ hh ho
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ BodyOrientation1454.legal orientations_legal hr,orientations_run mir H T i hH hT ho]
  simp [shiftConfig,BodyOrientation1454.code,ThresholdNative1365.code] <;> omega

#print axioms legal
#print axioms orientations_run
#print axioms run
end ATG.PaperII.BodyDispatchLink1454
