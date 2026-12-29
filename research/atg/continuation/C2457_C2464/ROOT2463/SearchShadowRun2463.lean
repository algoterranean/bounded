import SearchShadowStep2463

namespace ATG.PaperII.SearchShadow2463
open PaperI.Native Loader
open FairProducer (iterate)
noncomputable section
set_option maxHeartbeats 2000000

def SearchGood (c:Config):Prop:=
  (∀ i,(c.workCells.getD 0 []).getD i 0<3) ∧
  (∀ i,(c.workCells.getD 1 []).getD i 0<3)

theorem good_set (l:List Nat)(h:∀ i,l.getD i 0<3)(i x:Nat)(hx:x<3):
    ∀ j,(l.set i x).getD j 0<3 :=by
  intro j
  rw [List.getD_eq_getElem?_getD,List.getElem?_set]
  by_cases he:i=j
  · rw [if_pos he]
    split <;> simpa using hx
  · rw [if_neg he,←List.getD_eq_getElem?_getD]
    exact h j

theorem initial_good (C:Code)(T:Nat):SearchGood (initial .search (some C) T):=by
  constructor <;> intro i <;> simp [initial,tapes,List.getElem?_replicate] <;> split <;> decide

theorem step_good (C:Code)(F:Bits)(c:Config)(h:Legal .search C)(hg:SearchGood c):
    SearchGood (step .search (some C) F c) :=by
  by_cases hl:c.state<C.q
  · have hbound:rowIndex .search c.state (inputSymbol F c.inputHead) [scan0 c,scan1 c]<C.rows.length:=by
      rw [h.2.1]
      apply rowIndex_bound _ _ _ _ _ hl (inputSymbol_bound _ _) rfl
      exact by simpa [scan0,scan1] using And.intro (hg.1 (c.workHeads.getD 0 0)) (hg.2 (c.workHeads.getD 1 0))
    have hrow:rowOK .search C.q (actualRule .search C F c)=true:=by
      apply h.2.2
      unfold actualRule
      rw [search_scanned,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hbound]
      exact List.getElem_mem hbound
    let r:=actualRule .search C F c
    have h0:=good_set (c.workCells.getD 0 []) hg.1 (c.workHeads.getD 0 0) (a r 0)
      (action_bound C.q r hrow 0)
    have h1:=good_set (c.workCells.getD 1 []) hg.2 (c.workHeads.getD 1 0) (a r 1)
      (action_bound C.q r hrow 1)
    simp only [step,hl,if_true]
    change SearchGood (applyRow .search F c r)
    constructor
    · intro i
      simpa [applyRow,tapes,a,List.range_succ] using h0 i
    · intro i
      simpa [applyRow,tapes,a,List.range_succ] using h1 i
  · simpa [step,hl] using hg

theorem search_iter_good (C:Code)(F:Bits)(T n:Nat)(h:Legal .search C):
    SearchGood (iterate (step .search (some C) F) (initial .search (some C) T) n):=by
  induction n with
  | zero=>exact initial_good C T
  | succ n ih=>exact step_good C F _ h ih

theorem search_output_bound (C:Code)(F:Bits)(T n:Nat):
    (iterate (step .search (some C) F) (initial .search (some C) T) n).output.length≤n:=by
  induction n with
  | zero=>simp [iterate,initial]
  | succ n ih=>
    obtain ⟨suffix,hs,he⟩:=step_append_only .search (some C) F
      (iterate (step .search (some C) F) (initial .search (some C) T) n)
    simp only [iterate,he,List.length_append]
    omega

/-- Entire paid variable-bound search execution simulated by the
already available decision code state chronology. Every append is
retained in the third physical tape. -/
theorem shadow_run (C:Code)(F:Bits)(T n:Nat)(h:Legal .search C)(hn:n≤T):
    iterate (step .decision (some (shadowCode C)) F) (initial .decision (some (shadowCode C)) T) n=
      shadowConfig T (iterate (step .search (some C) F) (initial .search (some C) T) n):=by
  induction n with
  | zero=>exact shadow_initial C T h
  | succ n ih=>
    simp only [iterate]
    rw [ih (by omega)]
    let c:=iterate (step .search (some C) F) (initial .search (some C) T) n
    have hg:=search_iter_good C F T n h
    have hb:=search_output_bound C F T n
    exact shadow_step T C F c h (by change c.output.length≤T; exact hb.trans (by omega))
      (hg.1 _) (hg.2 _)

def extractedOutput (c:Config):Bits:=
  ((c.workCells.getD 2 []).take (c.workHeads.getD 2 0)).map (fun s=>decide (s=2))

theorem extract_shadow (T:Nat)(c:Config):extractedOutput (shadowConfig T c)=c.output:=by
  have hTake:List.take c.output.length (outCells T c.output)=c.output.map outputSymbol:=by
    unfold outCells
    rw [←List.length_map (f:=outputSymbol) (as:=c.output)]
    exact List.take_left
  simp [extractedOutput,shadowConfig,hTake,List.map_map,outputSymbol,Function.comp_def]

/-- Literal final output of any bounded search run, after timeout/reject
convention. The output can now be obtained from a single bounded
decision interpreter applied to the translated code with explicit
paid unary time. -/
theorem search_from_shadow (C:Code)(F:Bits)(T:Nat)(h:Legal .search C):
    let a:=iterate (step .search (some C) F) (initial .search (some C) T) T
    let b:=iterate (step .decision (some (shadowCode C)) F) (initial .decision (some (shadowCode C)) T) T
    (if a.state==C.q then a.output else []) =
    (if b.state==(shadowCode C).q then extractedOutput b else []) :=by
  dsimp only
  rw [shadow_run C F T T h le_rfl,extract_shadow]
  rfl

#print axioms search_iter_good
#print axioms shadow_run
#print axioms extract_shadow
#print axioms search_from_shadow
end
end ATG.PaperII.SearchShadow2463
