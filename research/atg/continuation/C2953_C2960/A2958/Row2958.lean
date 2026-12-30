import Sweeps2958
import Boundaries2958
namespace A2958
open PNP.TM PNP.TM.SegmentScan
open PaperI.ConventionalTrack PaperI.Native
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
theorem dyn_row_start_growth (E F:Bits) (C:Code) {M:Nat} (G:TM M) (T i H:Nat) (c:PaperI.Native.Config)
    (hp:parseMarked .decision E=some C) (h:Inv .decision (some C) F T i c) (hs:c.state<C.q)
    (hi:i≤T) (hH:i≤H) (hF:F.length+1≤H)
    (s:Fin (C.q+2)) (he:s.val=c.state) (left rest:List Symbol) :
    ∃ d:Fin (C.q+2), d.val=(PaperI.Native.step .decision (some C) F c).state ∧
      steps (nativeCaller C G) ⟨.running (oldIndex (B:=C.q+2) (M:=M) (readyState C s)),preparedTape F c H left rest⟩ (48*(H+1)+12)=
        ⟨.running (growIndex (A:=Fintype.card (FullState C.q)) d G.start),preparedTape F (PaperI.Native.step .decision (some C) F c) H left rest⟩ := by
  let cols:=nativeGrid F c H
  let m:=expectedMem F c
  let o:=originMask c
  let r:=rowFromMemory C s.val m
  let A:=actualPlan r m
  let L:=actualLeft r o
  let cols':=forwardGrid A zeroCarry cols
  let J:=12*(H+1)
  have hlen:cols.length=H+1:=native_grid_length F c H
  have hlen':cols'.length=H+1:=by simp [cols',forward_length,hlen]
  have hactive:s.val<C.q:=by rw [he];exact hs
  have hrow:r=actualRule .decision C F c:=by
    dsimp [r,m];rw [he];exact actual_row_memory C F T i c h
  have hlegal:=actualRule_legal (F:=F) hp hs (inv_scanned h)
  have hd: (nextSource C s m).val=(PaperI.Native.step .decision (some C) F c).state:=by
    change r.dest%(C.q+2)=_
    rw [hrow,Nat.mod_eq_of_lt (by have:=hlegal.1;omega)]
    simp [PaperI.Native.step,hs,applyRow]

  -- Read actual values in the first physical sweep.
  have hread:=actual_native_read_scan C F T i H c h hH hF zeroMem (.mark::.mark::left) rest
  have hread':steps (nativeCaller C G)
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (readyState C s)),preparedTape F c H left rest⟩ (J+1)=
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m zeroCarry zeroCarry 0 3 0)),
        fromRight ((gridSymbols cols).reverse++(.mark::.mark::left)) (.mark::rest)⟩:=by
    have ht:=running_embedding readMachine (nativeCaller C G) (fun v=>oldIndex (B:=C.q+2) (M:=M) (readEmbed s zeroCarry zeroCarry v))
      (dyn_read_embed C G s hactive zeroCarry zeroCarry) _ _ _ _ _ hread
    simpa only [readEmbed_exact,readyState,preparedTape,cols,m,J] using ht
  have hsw1:=dyn_right_read C G s hactive m zeroCarry zeroCarry
    ((gridSymbols cols).reverse++(.mark::.mark::left)) rest
  -- Inactive rewind recovers true first-column flags while preserving grid.
  obtain ⟨bs,hcols⟩:=grid_head_origin F c H
  have horig:fwdNext (nativeColumn F c 0)=o:=by
    funext j;exact origin_exact F c j
  have hb0:=no_back_origin zeroCarry cols (nativeColumn F c 0) bs hcols left (.mark::rest)
  rw [horig,hlen] at hb0
  have hrew:steps (nativeCaller C G)
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m zeroCarry zeroCarry 5 0 1)),
        fromLeft ((gridSymbols cols).reverse++(.mark::.mark::left)) (.mark::rest)⟩ (J+2)=
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m zeroCarry o 5 3 1)),
        fromLeft (.mark::left) (.mark::(gridSymbols cols++(.mark::rest)))⟩:=by
    have ht:=running_embedding (backMachine zeroCarry) (nativeCaller C G) (fun v=>oldIndex (B:=C.q+2) (M:=M) (sweepEmbed s m zeroCarry 1 v))
      (dyn_back_embed C G s m zeroCarry) _ _ _ _ _ hb0
    simpa only [sweepEmbed_exact,J] using ht
  have hsw2:=dyn_left_origin C G s m zeroCarry o left (gridSymbols cols++(.mark::rest))
  -- Forward write and rightward marker transport.
  have hfw0:=fwd_grid_boundary A zeroCarry cols (.mark::.mark::left) rest
  rw [hlen] at hfw0
  have hfw:steps (nativeCaller C G)
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o zeroCarry 0 0 3)),
        fromRight (.mark::.mark::left) (gridSymbols cols++(.mark::rest))⟩ (J+1)=
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o (finalCarry zeroCarry cols) 0 3 3)),
        fromRight ((gridSymbols cols').reverse++(.mark::.mark::left)) (.mark::rest)⟩:=by
    have ht:=running_embedding (fwdMachine A) (nativeCaller C G) (fun v=>oldIndex (B:=C.q+2) (M:=M) (sweepEmbed s m o 3 v))
      (dyn_forward_embed C G s m o) _ _ _ _ _ hfw0
    simpa only [sweepEmbed_exact,J,cols'] using ht
  have hsw3:=dyn_right_forward C G s m o (finalCarry zeroCarry cols)
    ((gridSymbols cols').reverse++(.mark::.mark::left)) rest
  -- Reverse leftward marker transport.
  have hback0:=back_grid_boundary L zeroCarry cols' left (.mark::rest)
  rw [hlen'] at hback0
  have hback:steps (nativeCaller C G)
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o zeroCarry 5 0 4)),
        fromLeft ((gridSymbols cols').reverse++(.mark::.mark::left)) (.mark::rest)⟩ (J+2)=
      ⟨.running (oldIndex (B:=C.q+2) (M:=M) (fullState s m o (finalCarry zeroCarry cols'.reverse) 5 3 4)),
        fromLeft (.mark::left) (.mark::(gridSymbols (fullGrid A L cols)++(.mark::rest)))⟩:=by
    have ht:=running_embedding (backMachine L) (nativeCaller C G) (fun v=>oldIndex (B:=C.q+2) (M:=M) (sweepEmbed s m o 4 v))
      (dyn_backward_embed C G s m o) _ _ _ _ _ hback0
    simpa only [sweepEmbed_exact,J,fullGrid,cols'] using ht
  have hsw4:=dyn_left_backward C G s m o (finalCarry zeroCarry cols'.reverse) left
    (gridSymbols (fullGrid A L cols)++(.mark::rest))
  have hw:fullGrid A L cols=nativeGrid F (PaperI.Native.step .decision (some C) F c) H:=by
    dsimp [A,L,r,cols,m,o]
    rw [he]
    exact active_native_grid_exact E F C T i H c hp hs h hi hH hF
  have hjoin:=chain (chain (chain (chain (chain (chain (chain hread' (j:=1) hsw1) hrew) hsw2) hfw) (j:=1) hsw3) hback) hsw4
  have htime:(J+1+1+(J+2)+2+(J+1)+1+(J+2)+2)=48*(H+1)+12:=by dsimp [J];omega
  rw [htime,hw] at hjoin
  exact ⟨nextSource C s m,hd,hjoin⟩


#print axioms dyn_row_start_growth
end
end A2958
