import AuxRowPad
/-! Fixed actual width-extension to body copy source per orientation/mode.
The occupied mode tape stays intact, body starts at original cursor,
and previously emitted widened header is retained. -/
namespace ATG.PaperII.ExtendBodyLink1446
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add tab)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.RowPadNative1333 (countCell count_lt widenPad)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

def code (mir mode:Bool):Code:=branchCode (ExtendWidth1446.code mir) (AuxRowPad1446.code mir mode) 0 4

theorem legal (mir mode:Bool):Legal .search (code mir mode):=branch_legal _ _ _ _ (ExtendWidth1446.legal _) (AuxRowPad1446.legal _ _) (by change 0≤4;decide) (by change 4≤4;decide)

theorem parse (mir mode:Bool):parseMarked .search (markedCode .search (code mir mode))=some (code mir mode):=serialize_exact _ _ (legal mir mode)

theorem ready_ext (mir mode:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (ExtendWidth1446.code mir)) F T i (ExtendWidth1446.C mir mode T 0 h 0 w o):=by
  cases mir <;> simp [PaperI.Native.Inv,ExtendWidth1446.C,ATG.PaperII.ThresholdNative1365.orient,ATG.PaperII.UnaryHalve1349.cfg,ATG.PaperII.UnaryHalve1349.flipCfg,ATG.PaperII.CountedCycle1381.out,ExtendWidth1446.code,codeQ,tapes,tab,hh,ho] <;>
    first | exact ⟨fun a ha=>count_lt _ _,fun a ha=>ExtendWidth1446.aux_lt _ _⟩ | exact ⟨fun a ha=>ExtendWidth1446.aux_lt _ _,fun a ha=>count_lt _ _⟩

theorem ready_body (mir mode:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i) (hi:1≤i):
    Inv .search (some (AuxRowPad1446.code mir mode)) F T i (AuxRowPad1446.cfg mir mode T w 0 h 1 o):=by
  cases mir <;> simp [PaperI.Native.Inv,AuxRowPad1446.cfg,ATG.PaperII.ThresholdNative1365.orient,ATG.PaperII.UnaryHalve1349.cfg,ATG.PaperII.UnaryHalve1349.flipCfg,ATG.PaperII.CountedCycle1381.out,AuxRowPad1446.code,codeQ,tapes,tab,hh,ho,hi] <;>
    first | exact ⟨fun a ha=>count_lt _ _,fun a ha=>ExtendWidth1446.aux_lt _ _⟩ | exact ⟨fun a ha=>ExtendWidth1446.aux_lt _ _,fun a ha=>count_lt _ _⟩

theorem linked_prefix (mir mode:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hT:w+12≤T) (hh:h≤F.length+1) (ho:o.length≤i):
    iterate (step .search (some (code mir mode)) F) (ExtendWidth1446.C mir mode T 0 h 0 w o) (2*w+26)=
      shiftConfig 15 (AuxRowPad1446.cfg mir mode T (w+12) 0 h 1 o):=by
  unfold code
  rw [prefix_iter _ _ _ _ _ _ T i _ (ExtendWidth1446.legal _) (ready_ext mir mode F T h w i o hh ho) (by rw [ExtendWidth1446.state_of];change 0<15;decide)
    (fun j hj=>ExtendWidth1446.live mir mode F T h w j o hT hh hj),ExtendWidth1446.run mir mode F T h w o hT hh]
  cases mir <;> rfl

def elapsed (H:Code):Nat:=2*width H.q+26+(H.rows.length*(2*rowWidth .search H.q+3)+1)

theorem run (mir:Bool) (H:Code) (T:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T):
    let w:=rowWidth .search H.q
    let D:=bodyBits .search H.q H.rows
    iterate (step .search (some (code mir (widenPad H.q))) (widthHeader H.q++D))
      (ExtendWidth1446.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))) (elapsed H)=
      shiftConfig 15 (AuxRowPad1446.cfg mir (widenPad H.q) T w 3 ((widthHeader H.q++D).length+1) 1 (widthHeader (H.q+2)++FlaggedWire1325.widenBody H.q D)):=by
  intro w D
  let q:=H.q
  let mode:=widenPad q
  let F:=widthHeader q++D
  let o:=widthHeader (q+2)
  let i:=o.length+1
  have hh:q+2≤F.length+1:=by simp [F,widthHeader]
  have ho:o.length≤i:=by dsimp [i];omega
  have hi:1≤i:=by dsimp [i];omega
  have hw:w=width q+12:=rfl
  change iterate (step .search (some (code mir mode)) F) (ExtendWidth1446.C mir mode T 0 (q+2) 0 (width q) o) (elapsed H)=_
  rw [elapsed,iterate_add,linked_prefix mir mode F T (q+2) (width q) i o (by change width H.q+12+1≤T at hT;change width H.q+12≤T;omega) hh ho]
  change iterate (step .search (some (branchCode (ExtendWidth1446.code mir) (AuxRowPad1446.code mir mode) 0 4)) F)
    (shiftConfig (ExtendWidth1446.code mir).q (AuxRowPad1446.cfg mir mode T w 0 (q+2) 1 o)) (H.rows.length*(2*w+3)+1)=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ExtendWidth1446.legal _) (AuxRowPad1446.legal _ _) (ready_body mir mode F T _ w i o hh ho hi),AuxRowPad1446.native_old_body mir H T hH hT]
  rfl

theorem elapsed_legal (H:Code) (hH:Legal .search H):elapsed H=2*width H.q+27+36*H.q*(2*(width H.q+12)+3):=by
  unfold elapsed rowWidth fields
  rw [hH.2.1,search_scans]
  have he:H.q*36=36*H.q:=by omega
  rw [he]
  change 2*width H.q+26+(36*H.q*(2*(width H.q+12)+3)+1)=_
  omega

def control (mir:Bool) (q d b:Nat):Bool:=
  let H:=CappedSourceResult1292.simpleSearch q d b
  let w:=rowWidth .search H.q
  let D:=bodyBits .search H.q H.rows
  let T:=w+1
  decide (iterate (step .search (some (code mir (widenPad H.q))) (widthHeader H.q++D))
      (ExtendWidth1446.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))) (elapsed H)=
      shiftConfig 15 (AuxRowPad1446.cfg mir (widenPad H.q) T w 3 ((widthHeader H.q++D).length+1) 1 (widthHeader (H.q+2)++FlaggedWire1325.widenBody H.q D)))
example:control false 1 2 2=true:=by native_decide
example:control true 1 2 2=true:=by native_decide
example:control false 3 4 1=true:=by native_decide
example:control true 3 4 1=true:=by native_decide
#print axioms elapsed_legal
#print axioms legal
#print axioms run
end ATG.PaperII.ExtendBodyLink1446
