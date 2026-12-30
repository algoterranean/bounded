import SearchShadow2463

namespace ATG.PaperII.SearchShadow2463
open PaperI.Native Loader
noncomputable section
set_option maxHeartbeats 2000000

def outputSymbol (b:Bool):Nat:=if b then 2 else 1

def outCells (T:Nat)(out:Bits):List Nat:=
  out.map outputSymbol ++ List.replicate (T+1-out.length) 0

def shadowConfig (T:Nat)(c:Config):Config:=
  ⟨c.state,c.inputHead,[c.workHeads.getD 0 0,c.workHeads.getD 1 0,c.output.length,0,0],
    [c.workCells.getD 0 [],c.workCells.getD 1 [],outCells T c.output,
      List.replicate (T+1) 0,List.replicate (T+1) 0],[]⟩

theorem out_scan_blank (T:Nat)(out:Bits)(h:out.length≤T):
    (outCells T out).getD out.length 0=0 := by
  unfold outCells
  rw [List.getD_append_right _ _ _ _ (by simp),List.length_map,Nat.sub_self]
  exact List.getD_replicate _ (by omega)

theorem out_set (T:Nat)(out:Bits)(act:Nat)(h:out.length≤T)(ha:act<3):
    (outCells T out).set out.length act=outCells T (out++appendAction .search act) := by
  unfold outCells
  rw [List.set_append_right _ _ (by simp),List.length_map,Nat.sub_self]
  have hp:T+1-out.length=(T-out.length)+1:=by omega
  rw [hp,List.replicate_succ,List.set_cons_zero]
  have hA:act=0∨act=1∨act=2:=by omega
  rcases hA with rfl|rfl|rfl
  · simp [appendAction,hp,List.replicate_succ]
  · simp [appendAction,outputSymbol,List.map_append]
  · simp [appendAction,outputSymbol,List.map_append]

theorem out_move (out:Bits)(act:Nat):
    moveHead out.length (if act=0 then 1 else 2)=(out++appendAction .search act).length :=by
  by_cases h:act=0
  · simp [moveHead,appendAction,h]
  · simp [moveHead,appendAction,h]

theorem blank_set (T:Nat):(List.replicate (T+1) (0:Nat)).set 0 0=List.replicate (T+1) 0:=by
  rw [List.replicate_succ,List.set_cons_zero]

def scan0 (c:Config):Nat:=(c.workCells.getD 0 []).getD (c.workHeads.getD 0 0) 0
def scan1 (c:Config):Nat:=(c.workCells.getD 1 []).getD (c.workHeads.getD 1 0) 0

theorem search_scanned (c:Config):scannedWork .search c=[scan0 c,scan1 c]:=by
  simp [scannedWork,tapes,scan0,scan1,List.range_succ]

theorem shadow_scanned (T:Nat)(c:Config)(h:c.output.length≤T):
    scannedWork .decision (shadowConfig T c)=[scan0 c,scan1 c,0,0,0]:=by
  have hb:=out_scan_blank T c.output h
  have hz:(List.replicate (T+1) (0:Nat)).getD 0 0=0:=List.getD_replicate _ (by omega)
  simp [scannedWork,tapes,shadowConfig,scan0,scan1,List.range_succ]
  simpa [List.getD_eq_getElem?_getD] using hb

theorem shadow_apply (T:Nat)(F:Bits)(c:Config)(r:Row)
    (hout:c.output.length≤T)(ha:a r 5<3)(hlen:6≤r.actions.length):
    applyRow .decision F (shadowConfig T c) (shadowRow r)=
      shadowConfig T (applyRow .search F c r) :=by
  have hset:=out_set T c.output (a r 5) hout ha
  have hmove:=out_move c.output (a r 5)
  have hzero:=blank_set T
  simp [applyRow,tapes,shadowConfig,shadowRow,a,List.range_succ,appendAction,
    moveHead] at *
  have h2:r.actions[2]?.getD 0=r.actions[2]?.getD 1:=by rw [List.getElem?_eq_getElem (by omega : 2<r.actions.length)]; rfl
  have h3:r.actions[3]?.getD 0=r.actions[3]?.getD 1:=by rw [List.getElem?_eq_getElem (by omega : 3<r.actions.length)]; rfl
  have h4:r.actions[4]?.getD 0=r.actions[4]?.getD 1:=by rw [List.getElem?_eq_getElem (by omega : 4<r.actions.length)]; rfl
  simp [h2,h3,h4,hset,hmove]

theorem shadow_initial (C:Code)(T:Nat)(h:Legal .search C):
    initial .decision (some (shadowCode C)) T=shadowConfig T (initial .search (some C) T):=by
  have hq:=h.1
  have h1: C.rows≠[]:=by
    intro hh
    have hl:=h.2.1
    rw [hh,search_scans] at hl
    simp at hl
    omega
  simp [initial,shadowConfig,shadowCode,tapes,outCells,h1,show C.q≠0 by omega]

/-- The actual native search step is faithfully shadowed by one
decision step whenever the old machine's two scan symbols are legal
and one paid output cell remains. -/
theorem shadow_step (T:Nat)(C:Code)(F:Bits)(c:Config)(h:Legal .search C)
    (hout:c.output.length≤T)(h0:scan0 c<3)(h1:scan1 c<3):
    step .decision (some (shadowCode C)) F (shadowConfig T c)=
      shadowConfig T (step .search (some C) F c):=by
  by_cases hl:c.state<C.q
  · have hd:(shadowConfig T c).state<(shadowCode C).q:=hl
    simp only [step,hl,hd,if_true]
    have hr:actualRule .decision (shadowCode C) F (shadowConfig T c)=
        shadowRow (actualRule .search C F c):=by
      unfold actualRule
      rw [shadow_scanned T c hout,search_scanned]
      change _=shadowRow (C.rows.getD _ _)
      exact shadowRuleAt C h c.state (inputSymbol F c.inputHead) _ _ _ _ _ hl
        (inputSymbol_bound _ _) h0 h1 (by decide) (by decide) (by decide)
    rw [hr]
    have hbound:rowIndex .search c.state (inputSymbol F c.inputHead) [scan0 c,scan1 c]<C.rows.length:=by
      rw [h.2.1]
      apply rowIndex_bound _ _ _ _ _ hl (inputSymbol_bound _ _) rfl
      simpa using And.intro h0 h1
    have hrow:rowOK .search C.q (actualRule .search C F c)=true:=by
      apply h.2.2
      unfold actualRule
      rw [search_scanned,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hbound]
      exact List.getElem_mem hbound
    exact shadow_apply T F c _ hout (action_bound C.q _ hrow 5) (by
      simpa [fields] using (rowOK_iff .search C.q _).mp hrow |>.2.1.symm.le)
  · have hd:¬(shadowConfig T c).state<(shadowCode C).q:=hl
    simp [step,hl,hd]

#print axioms out_set
#print axioms shadow_apply
#print axioms shadow_initial
#print axioms shadow_step
end
end ATG.PaperII.SearchShadow2463
