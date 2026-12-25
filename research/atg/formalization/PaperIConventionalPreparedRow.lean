import PaperIConventionalNativePayload
import PaperIConventionalPhysicalEntries

/-! One complete actual PNP row on an already prepared six-track grid.
The same finite machine executes all four sweeps and boundary dispatches.
The row's native destination and every post-row flag/payload are exact.
The supplied grid width/initialization remain explicit. -/
namespace PaperI.ConventionalTrack
open PNP.TM PNP.TM.SegmentScan PaperI.Native
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

def readyState (C:Code) (s:Fin (C.q+2)) :=
  fullState s zeroMem zeroCarry zeroCarry 0 0 0

def preparedTape (F:Bits) (c:PaperI.Native.Config) (H:Nat) (left rest:List Symbol) : Tape :=
  fromRight (.mark::.mark::left) (gridSymbols (nativeGrid F c H)++(.mark::rest))

theorem grid_head_origin (F:Bits) (c:PaperI.Native.Config) (H:Nat) :
    ∃ bs, nativeGrid F c H=nativeColumn F c 0::bs := by
  unfold nativeGrid
  rw [List.range_succ_eq_map]
  exact ⟨_,rfl⟩

theorem native_ready_row (E F:Bits) (C:Code) (T i H:Nat) (c:PaperI.Native.Config)
    (hp:parseMarked .decision E=some C) (h:Inv .decision (some C) F T i c) (hs:c.state<C.q)
    (hi:i≤T) (hH:i≤H) (hF:F.length+1≤H)
    (s:Fin (C.q+2)) (he:s.val=c.state) (left rest:List Symbol) :
    ∃ d:Fin (C.q+2), d.val=(PaperI.Native.step .decision (some C) F c).state ∧
      steps (fullMachine C) ⟨.running (readyState C s),preparedTape F c H left rest⟩ (48*(H+1)+12)=
        ⟨.running (readyState C d),preparedTape F (PaperI.Native.step .decision (some C) F c) H left rest⟩ := by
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
  have hread':steps (fullMachine C)
      ⟨.running (readyState C s),preparedTape F c H left rest⟩ (J+1)=
      ⟨.running (fullState s m zeroCarry zeroCarry 0 3 0),
        fromRight ((gridSymbols cols).reverse++(.mark::.mark::left)) (.mark::rest)⟩:=by
    have ht:=running_embedding readMachine (fullMachine C) (readEmbed s zeroCarry zeroCarry)
      (read_active_embed C s hactive zeroCarry zeroCarry) _ _ _ _ _ hread
    simpa only [readEmbed_exact,readyState,preparedTape,cols,m,J] using ht
  have hsw1:=right_read_dispatch C s hactive m zeroCarry zeroCarry
    ((gridSymbols cols).reverse++(.mark::.mark::left)) rest
  -- Inactive rewind recovers true first-column flags while preserving grid.
  obtain ⟨bs,hcols⟩:=grid_head_origin F c H
  have horig:fwdNext (nativeColumn F c 0)=o:=by
    funext j;exact origin_exact F c j
  have hb0:=no_back_origin zeroCarry cols (nativeColumn F c 0) bs hcols left (.mark::rest)
  rw [horig,hlen] at hb0
  have hrew:steps (fullMachine C)
      ⟨.running (fullState s m zeroCarry zeroCarry 5 0 1),
        fromLeft ((gridSymbols cols).reverse++(.mark::.mark::left)) (.mark::rest)⟩ (J+2)=
      ⟨.running (fullState s m zeroCarry o 5 3 1),
        fromLeft (.mark::left) (.mark::(gridSymbols cols++(.mark::rest)))⟩:=by
    have ht:=running_embedding (backMachine zeroCarry) (fullMachine C) (sweepEmbed s m zeroCarry 1)
      (back_inactive_embed C s m zeroCarry) _ _ _ _ _ hb0
    simpa only [sweepEmbed_exact,J] using ht
  have hsw2:=left_origin_dispatch C s m zeroCarry o left (gridSymbols cols++(.mark::rest))
  -- Forward write and rightward marker transport.
  have hfw0:=fwd_grid_boundary A zeroCarry cols (.mark::.mark::left) rest
  rw [hlen] at hfw0
  have hfw:steps (fullMachine C)
      ⟨.running (fullState s m o zeroCarry 0 0 3),
        fromRight (.mark::.mark::left) (gridSymbols cols++(.mark::rest))⟩ (J+1)=
      ⟨.running (fullState s m o (finalCarry zeroCarry cols) 0 3 3),
        fromRight ((gridSymbols cols').reverse++(.mark::.mark::left)) (.mark::rest)⟩:=by
    have ht:=running_embedding (fwdMachine A) (fullMachine C) (sweepEmbed s m o 3)
      (forward_embed C s m o) _ _ _ _ _ hfw0
    simpa only [sweepEmbed_exact,J,cols'] using ht
  have hsw3:=right_forward_dispatch C s m o (finalCarry zeroCarry cols)
    ((gridSymbols cols').reverse++(.mark::.mark::left)) rest
  -- Reverse leftward marker transport.
  have hback0:=back_grid_boundary L zeroCarry cols' left (.mark::rest)
  rw [hlen'] at hback0
  have hback:steps (fullMachine C)
      ⟨.running (fullState s m o zeroCarry 5 0 4),
        fromLeft ((gridSymbols cols').reverse++(.mark::.mark::left)) (.mark::rest)⟩ (J+2)=
      ⟨.running (fullState s m o (finalCarry zeroCarry cols'.reverse) 5 3 4),
        fromLeft (.mark::left) (.mark::(gridSymbols (fullGrid A L cols)++(.mark::rest)))⟩:=by
    have ht:=running_embedding (backMachine L) (fullMachine C) (sweepEmbed s m o 4)
      (backward_embed C s m o) _ _ _ _ _ hback0
    simpa only [sweepEmbed_exact,J,fullGrid,cols'] using ht
  have hsw4:=left_backward_dispatch C s m o (finalCarry zeroCarry cols'.reverse) left
    (gridSymbols (fullGrid A L cols)++(.mark::rest))
  have hw:fullGrid A L cols=nativeGrid F (PaperI.Native.step .decision (some C) F c) H:=by
    dsimp [A,L,r,cols,m,o]
    rw [he]
    exact active_native_grid_exact E F C T i H c hp hs h hi hH hF
  have hjoin:=chain (chain (chain (chain (chain (chain (chain hread' (j:=1) hsw1) hrew) hsw2) hfw) (j:=1) hsw3) hback) hsw4
  have htime:(J+1+1+(J+2)+2+(J+1)+1+(J+2)+2)=48*(H+1)+12:=by dsimp [J];omega
  rw [htime,hw] at hjoin
  exact ⟨nextSource C s m,hd,hjoin⟩

#print axioms grid_head_origin
#print axioms native_ready_row
end
end PaperI.ConventionalTrack
