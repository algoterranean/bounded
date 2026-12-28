import PaperI
namespace DirectPhase1128
open PaperI.Native

-- Phase uses two actual source work tapes, the output tape, a read-only
-- unary clock tape, and one scratch tape. Terminal labels in this phase
-- are placeholders to be relabelled to a verifier/reject macro.
def liftRow (r : Row) (out clock scratch : Nat) : Row :=
 ⟨r.dest,[
  r.actions.getD 0 0, r.actions.getD 1 0,
  if r.actions.getD 5 0=0 then out else r.actions.getD 5 0-1,
  clock,scratch,
  r.actions.getD 2 1,r.actions.getD 3 1,r.actions.getD 4 1,
  if r.actions.getD 5 0=0 then 1 else 2,2,1]⟩

def timeoutRow (q w v o c x : Nat) : Row :=
 ⟨q+1,[w,v,o,c,x,1,1,1,1,1,1]⟩

theorem liftRow_legal (q : Nat) (r : Row) (o c x : Nat)
 (hr : rowOK .search q r=true) (ho:o<3) (hc:c<3) (hx:x<3) :
 rowOK .decision q (liftRow r o c x)=true := by
  obtain ⟨hd,hl,ha⟩:=(rowOK_iff _ _ _).mp hr
  have h0 := valid_getD ha 0 0 (by decide)
  have h1 := valid_getD ha 1 0 (by decide)
  have h2 := valid_getD ha 2 1 (by decide)
  have h3 := valid_getD ha 3 1 (by decide)
  have h4 := valid_getD ha 4 1 (by decide)
  have h5 := valid_getD ha 5 0 (by decide)
  apply (rowOK_iff _ _ _).mpr
  simp [liftRow,fields,hd,h0,h1,h2,h3,h4,ho,hc,hx]
  simp only [List.getD_eq_getElem?_getD] at h0 h1 h2 h3 h4 h5
  split <;> omega

theorem timeout_legal (q w v o c x : Nat)
 (hw:w<3)(hv:v<3)(ho:o<3)(hc:c<3)(hx:x<3) :
 rowOK .decision q (timeoutRow q w v o c x)=true := by
  apply (rowOK_iff _ _ _).mpr
  simp [timeoutRow,fields,hw,hv,ho,hc,hx]

-- A decision scan row is exactly a search row followed by three trits.
theorem scan_div (s a w v o c x : Nat) (ho:o<3)(hc:c<3)(hx:x<3) :
 rowIndex .decision s a [w,v,o,c,x] / 27 = rowIndex .search s a [w,v] := by
  simp [rowIndex,scanCode,search_scans,decision_scans]
  omega

theorem scan_extra (s a w v o c x : Nat) (ho:o<3)(hc:c<3)(hx:x<3) :
 let j:=rowIndex .decision s a [w,v,o,c,x]
 j%27/9=o ∧ j%9/3=c ∧ j%3=x := by
  simp [rowIndex,scanCode,search_scans,decision_scans]
  omega

-- Exactly 27 decision scan rows for each source row, expanded by
-- actual row number. At exhausted clock the phase rejects.
def phaseRow (C : Code) (j : Nat) : Row :=
 let o:=j%27/9
 let c:=j%9/3
 let x:=j%3
 if c=1 then liftRow (C.rows.getD (j/27) (defaultRow C.q)) o c x
 else timeoutRow C.q (j%243/81) (j%81/27) o c x

def phaseCode (C : Code) : Code :=
 ⟨C.q,(List.range (C.q*972)).map (phaseRow C)⟩

theorem phase_rows_length (C : Code) : (phaseCode C).rows.length=C.q*972 := by simp [phaseCode]

theorem phaseRow_legal (E : Bits) (C : Code) (hp:parseMarked .search E=some C)
 (j : Nat) (hj:j<C.q*972) : rowOK .decision C.q (phaseRow C j)=true := by
  have hsrc := parseMarked_rows hp
  unfold phaseRow
  dsimp only
  split
  · apply liftRow_legal
    · apply (rowOK_iff _ _ _).mpr
      exact hsrc.2 _ (getD_mem (by rw [hsrc.1,search_scans];omega))
    · omega
    · omega
    · omega
  · apply timeout_legal <;> omega

theorem phase_code_legal (E : Bits) (C : Code) (hp:parseMarked .search E=some C) :
 0<C.q ∧ (phaseCode C).rows.length=C.q*scans .decision ∧
 ∀ r∈(phaseCode C).rows,rowOK .decision C.q r=true := by
  have hq:0<C.q:=(parseMarked_exact hp).choose_spec.2.1
  refine ⟨hq,by simp [phaseCode,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  exact phaseRow_legal E C hp j (List.mem_range.mp hj)

def embed (c : Config) (out clock extra : List Nat) (hOut hClock hExtra : Nat) : Config :=
 ⟨c.state,c.inputHead,[c.workHeads.getD 0 0,c.workHeads.getD 1 0,hOut,hClock,hExtra],
  [c.workCells.getD 0 [],c.workCells.getD 1 [],out,clock,extra],[]⟩

-- A literal one-step row equality in the exact native Config and applyRow
-- representation, without imposing a toy abstract machine.
theorem lifted_apply_exact (F : Bits) (cfg : Config) (r : Row)
 (out clock extra : List Nat) (hOut hClock hExtra : Nat) :
 applyRow .decision F (embed cfg out clock extra hOut hClock hExtra)
   (liftRow r (out.getD hOut 0) (clock.getD hClock 0) (extra.getD hExtra 0)) =
 embed (applyRow .search F cfg r)
  (out.set hOut (if r.actions.getD 5 0=0 then out.getD hOut 0 else r.actions.getD 5 0-1))
  (clock.set hClock (clock.getD hClock 0))
  (extra.set hExtra (extra.getD hExtra 0))
  (moveHead hOut (if r.actions.getD 5 0=0 then 1 else 2))
  (moveHead hClock 2) (moveHead hExtra 1) := by
  simp [applyRow,embed,liftRow,tapes,List.range_succ,appendAction]

theorem phase_select (C : Code) (F : Bits) (cfg : Config)
 (out clock extra : List Nat) (hOut hClock hExtra : Nat)
 (hs:cfg.state<C.q) (hw:∀ a∈scannedWork .search cfg,a<3)
 (ho:out.getD hOut 0<3) (hc:clock.getD hClock 0=1) (hx:extra.getD hExtra 0<3) :
 actualRule .decision (phaseCode C) F (embed cfg out clock extra hOut hClock hExtra)=
 liftRow (actualRule .search C F cfg) (out.getD hOut 0) 1 (extra.getD hExtra 0) := by
  let w:=(cfg.workCells.getD 0 []).getD (cfg.workHeads.getD 0 0) 0
  let v:=(cfg.workCells.getD 1 []).getD (cfg.workHeads.getD 1 0) 0
  let a:=inputSymbol F cfg.inputHead
  have hscanS : scannedWork .search cfg=[w,v]:=by simp [scannedWork,tapes,List.range_succ,w,v]
  have hscanD : scannedWork .decision (embed cfg out clock extra hOut hClock hExtra)=
     [w,v,out.getD hOut 0,1,extra.getD hExtra 0]:=by
    simpa [scannedWork,embed,tapes,List.range_succ,w,v,List.getD_eq_getElem?_getD] using hc
  let idx := rowIndex .decision cfg.state a [w,v,out.getD hOut 0,1,extra.getD hExtra 0]
  have hwork : ∀ x∈[w,v,out.getD hOut 0,1,extra.getD hExtra 0],x<3:=by
    intro z hz
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact hw w (by rw [hscanS];simp)
    · exact hw v (by rw [hscanS];simp)
    · exact ho
    · decide
    · exact hx
  have hi : idx<C.q*972:=rowIndex_bound .decision C.q _ _ _ hs (inputSymbol_bound _ _) (by simp [tapes]) hwork
  have hd:=scan_div cfg.state a w v (out.getD hOut 0) 1 (extra.getD hExtra 0) ho (by decide) hx
  have he:=scan_extra cfg.state a w v (out.getD hOut 0) 1 (extra.getD hExtra 0) ho (by decide) hx
  unfold actualRule
  rw [hscanD,hscanS]
  change (phaseCode C).rows.getD idx (defaultRow C.q)=_
  have helem : (phaseCode C).rows.getD idx (defaultRow C.q)=phaseRow C idx:=by
    simp [phaseCode,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
  rw [helem]
  change phaseRow C idx=liftRow (C.rows.getD (rowIndex .search cfg.state a [w,v]) (defaultRow C.q)) _ _ _
  unfold phaseRow
  simp only [idx,hd,he.1,he.2.1,he.2.2,if_true]

theorem phase_step (C : Code) (F : Bits) (cfg : Config)
 (out clock extra : List Nat) (hOut hClock hExtra : Nat)
 (hs:cfg.state<C.q) (hw:∀ a∈scannedWork .search cfg,a<3)
 (ho:out.getD hOut 0<3) (hc:clock.getD hClock 0=1) (hx:extra.getD hExtra 0<3) :
 let r:=actualRule .search C F cfg
 step .decision (some (phaseCode C)) F (embed cfg out clock extra hOut hClock hExtra)=
 embed (step .search (some C) F cfg)
  (out.set hOut (if r.actions.getD 5 0=0 then out.getD hOut 0 else r.actions.getD 5 0-1))
  (clock.set hClock 1)
  (extra.set hExtra (extra.getD hExtra 0))
  (moveHead hOut (if r.actions.getD 5 0=0 then 1 else 2))
  (moveHead hClock 2) (moveHead hExtra 1) := by
  have hsd:(embed cfg out clock extra hOut hClock hExtra).state<(phaseCode C).q:=hs
  rw [step,if_pos hsd,phase_select C F cfg out clock extra hOut hClock hExtra hs hw ho hc hx]
  have he:=lifted_apply_exact F cfg (actualRule .search C F cfg) out clock extra hOut hClock hExtra
  rw [hc] at he
  rw [he]
  simp [step,hs,hc]

#print axioms liftRow_legal
#print axioms timeout_legal
#print axioms scan_div
#print axioms scan_extra
#print axioms phase_rows_length
#print axioms phaseRow_legal
#print axioms phase_code_legal
#print axioms lifted_apply_exact
#print axioms phase_select
#print axioms phase_step
end DirectPhase1128
