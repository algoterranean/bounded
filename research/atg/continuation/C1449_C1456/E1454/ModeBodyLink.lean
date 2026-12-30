import ModeProbe
/-! One fixed native mode probe and both padded/unpadded body blocks
per physically selected orientation. -/
namespace ATG.PaperII.ModeBodyLink1454
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (branch_legal suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.RowPadNative1333 (widenPad)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

def pair (mir:Bool):Code:=branchCode (ExtendBodyLink1446.code mir false) (ExtendBodyLink1446.code mir true) 18 19

def code (mir:Bool):Code:=branchCode (ModeProbe1454.code mir) (pair mir) 0 18

theorem pair_legal (mir:Bool):Legal .search (pair mir):=branch_legal _ _ _ _ (ExtendBodyLink1446.legal _ _) (ExtendBodyLink1446.legal _ _) (by change 18≤19;decide) (by change 19≤19;decide)

theorem legal (mir:Bool):Legal .search (code mir):=branch_legal _ _ _ _ (ModeProbe1454.legal mir) (pair_legal mir) (by change 0≤37;decide) (by change 18≤37;decide)

theorem ready_probe (mir pad:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (ModeProbe1454.code mir)) F T i (ModeProbe1454.C mir pad T 0 h 0 w o):=by
  rw [ModeProbe1454.ready_ext]
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ExtendBodyLink1446.ready_ext mir pad F T h w i o hh ho
  exact ⟨by rw [ExtendWidth1446.state_of];exact Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

theorem ready_body (mir pad:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (ExtendBodyLink1446.code mir pad)) F T i (ExtendWidth1446.C mir pad T 0 h 0 w o):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ExtendBodyLink1446.ready_ext mir pad F T h w i o hh ho
  exact ⟨by rw [ExtendWidth1446.state_of];exact Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

theorem ready_pair (mir pad:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (pair mir)) F T i (shiftConfig (if pad then 18 else 0) (ExtendWidth1446.C mir pad T 0 h 0 w o)):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ready_body mir pad F T h w i o hh ho
  refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
  change (if pad then 18 else 0)+(ExtendWidth1446.C mir pad T 0 h 0 w o).state≤37
  rw [ExtendWidth1446.state_of];cases pad <;> decide

theorem dispatch (mir pad:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hT:1≤T) (hh:h≤F.length+1) (ho:o.length≤i):
    iterate (step .search (some (code mir)) F) (ModeProbe1454.C mir pad T 0 h 0 w o) 2=
      shiftConfig 2 (shiftConfig (if pad then 18 else 0) (ExtendWidth1446.C mir pad T 0 h 0 w o)):=by
  unfold code
  rw [prefix_iter _ _ _ _ _ _ T i _ (ModeProbe1454.legal _) (ready_probe mir pad F T h w i o hh ho) (by rw [ModeProbe1454.state_of];change 0<2;decide)
    (fun j hj=>ModeProbe1454.live mir pad F T h w j o hh hj),ModeProbe1454.run mir pad F T h w o hT hh]
  cases mir <;> cases pad <;> rfl

def raw (H:Code):Bits:=widthHeader H.q++bodyBits .search H.q H.rows

def emit (H:Code):Bits:=widthHeader (H.q+2)++FlaggedWire1325.widenBody H.q (bodyBits .search H.q H.rows)

def initialC (mir:Bool) (H:Code) (T:Nat):Config:=ExtendWidth1446.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))

def finalC (mir:Bool) (H:Code) (T:Nat):Config:=AuxRowPad1446.cfg mir (widenPad H.q) T (rowWidth .search H.q) 3 ((raw H).length+1) 1 (emit H)

theorem pair_run (mir:Bool) (H:Code) (T i:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T) (ho:(widthHeader (H.q+2)).length≤i):
    iterate (step .search (some (pair mir)) (raw H)) (shiftConfig (if widenPad H.q then 18 else 0) (initialC mir H T)) (ExtendBodyLink1446.elapsed H)=shiftConfig 33 (finalC mir H T):=by
  have hh:H.q+2≤(raw H).length+1:=by simp [raw,widthHeader]
  have he:=ExtendBodyLink1446.run mir H T hH hT
  change iterate (step .search (some (ExtendBodyLink1446.code mir (widenPad H.q))) (raw H)) (initialC mir H T) (ExtendBodyLink1446.elapsed H)=shiftConfig 15 (finalC mir H T) at he
  have hl:∀ j<ExtendBodyLink1446.elapsed H,(iterate (step .search (some (ExtendBodyLink1446.code mir (widenPad H.q))) (raw H)) (initialC mir H T) j).state<18:=fun j hj=>BodyLive1454.live mir H T j hH hT hj
  cases hm:widenPad H.q
  · rw [hm] at he hl
    rw [show shiftConfig (if false=true then 18 else 0) (initialC mir H T)=initialC mir H T by simp [shiftConfig]]
    have hi:Inv .search (some (ExtendBodyLink1446.code mir false)) (raw H) T i (initialC mir H T):=by unfold initialC;rw [hm];exact ready_body mir false _ T _ _ i _ hh ho
    unfold pair
    rw [prefix_iter _ _ _ _ _ _ T i _ (ExtendBodyLink1446.legal _ _) hi (by unfold initialC;rw [ExtendWidth1446.state_of];change 0<18;decide) hl,he]
    simp [branchCfg,ATG.PaperII.Comparator.branchDest,shiftConfig,ExtendBodyLink1446.code,ExtendWidth1446.code,AuxRowPad1446.code,branchCode,finalC,hm,AuxRowPad1446.cfg,ATG.PaperII.CountedCycle1381.out,ATG.PaperII.ThresholdNative1365.orient,ATG.PaperII.UnaryHalve1349.cfg,ATG.PaperII.UnaryHalve1349.flipCfg]
    cases mir <;> rfl
  · rw [hm] at he
    have hi:Inv .search (some (ExtendBodyLink1446.code mir true)) (raw H) T i (initialC mir H T):=by unfold initialC;rw [hm];exact ready_body mir true _ T _ _ i _ hh ho
    change iterate (step .search (some (branchCode (ExtendBodyLink1446.code mir false) (ExtendBodyLink1446.code mir true) 18 19)) (raw H)) (shiftConfig (ExtendBodyLink1446.code mir false).q (initialC mir H T)) (ExtendBodyLink1446.elapsed H)=_
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ExtendBodyLink1446.legal _ _) (ExtendBodyLink1446.legal _ _) hi,he]
    simp [shiftConfig,ExtendBodyLink1446.code,ExtendWidth1446.code,AuxRowPad1446.code,branchCode] <;> omega

def elapsed (H:Code):Nat:=2+ExtendBodyLink1446.elapsed H

theorem run (mir:Bool) (H:Code) (T i:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T) (ho:(widthHeader (H.q+2)).length≤i):
    iterate (step .search (some (code mir)) (raw H)) (ModeProbe1454.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))) (elapsed H)=shiftConfig 35 (finalC mir H T):=by
  have hh:H.q+2≤(raw H).length+1:=by simp [raw,widthHeader]
  have ht:1≤T:=by change width H.q+12+1≤T at hT;omega
  rw [elapsed,iterate_add,dispatch mir _ _ T _ _ i _ ht hh ho]
  change iterate (step .search (some (branchCode (ModeProbe1454.code mir) (pair mir) 0 18)) (raw H))
    (shiftConfig (ModeProbe1454.code mir).q (shiftConfig (if widenPad H.q then 18 else 0) (initialC mir H T))) (ExtendBodyLink1446.elapsed H)=_
  have hr:Inv .search (some (pair mir)) (raw H) T i (shiftConfig (if widenPad H.q then 18 else 0) (initialC mir H T)):=ready_pair mir (widenPad H.q) (raw H) T (H.q+2) (width H.q) i (widthHeader (H.q+2)) hh ho
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ModeProbe1454.legal _) (pair_legal mir) hr,pair_run mir H T i hH hT ho]
  simp [shiftConfig,ModeProbe1454.code] <;> omega

#print axioms legal
#print axioms pair_run
#print axioms run
end ATG.PaperII.ModeBodyLink1454
