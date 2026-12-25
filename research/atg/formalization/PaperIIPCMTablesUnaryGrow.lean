import PaperIIPCMTablesClear
/-! Actual growth of the unary virtual input by one data bit: physical
scan of the paired sector, keeping all other cells unchanged. The
controller never receives the index as a native state or external value. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTablesUnaryGrow
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMClockSplice (Good read_good set_good)
open PCMCutoff (iter iter_add)
open SourceVirtualInput (inputTape)
def action (s _a w:Nat) : Action :=
  if s<5 then ⟨s+1,1,w,2⟩
  else if s=5 then
    if w=0 then ⟨7,1,2,1⟩ else ⟨6,1,w,2⟩
  else ⟨5,1,w,2⟩
def spec : Spec where
  q:=7
  action:=action
  pos:=by decide
  legal:=by
    intro s a w hs ha hw
    unfold action
    split
    · simp [hw];omega
    · split <;> (try split) <;> simp [hw]

theorem tick (F:Word) (T s h k:Nat) (A:List Nat)
    (hs:s<7) (hh:h ≤ F.length+1) (gA:Good A) :
    step .decision (some (code spec)) F (cfg T s h k A)=
    let r:=action s (inputSymbol F h) (A.getD k 0)
    cfg T r.dest h (moveHead k r.workMove) (A.set k r.write) := by
  rw [step_live _ _ _ _ _ _ _ hs (read_good _ _ gA)]
  have hi:(action s (inputSymbol F h) (A.getD k 0)).inputMove=1:=by
    unfold action;split <;> (try split) <;> (try split) <;> rfl
  simp only [spec,hi,moveInput,moveHead,Nat.add_sub_cancel,Nat.min_eq_right hh]
theorem start (F:Word) (T h b n:Nat) (A:List Nat)
    (hh:h ≤ F.length+1) (gA:Good A) (hn:n ≤ 5) :
    iter (step .decision (some (code spec)) F) (cfg T 0 h b A) n=cfg T n h (b+n) A := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [iter,ih (by omega),tick _ _ _ _ _ _ (by omega) hh gA]
    simp [action,show n<5 by omega,moveHead,Nat.add_assoc,PCMRight.set_same]

def unary (i:Nat):Word:=List.replicate i true
theorem unary_positive (L i j:Nat) (hj:1 ≤ j) (hji:j ≤ i) :
    (inputTape L (unary i)).getD j 0=2 := by
  have he:j-1 < i:=by omega
  cases j with
  | zero=>omega
  | succ j=>
    simp [inputTape,unary,PCMSearchBuffer.digit,List.getD_eq_getElem?_getD,
      List.getElem?_append_left,show j < i by omega]
theorem unary_zero (L i:Nat) :
    (inputTape L (unary i)).getD (i+1) 0=0 := by
  simp [inputTape,unary,PCMSearchBuffer.digit,List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem pass_pair (F:Word) (T h b L i j:Nat) (A:List Nat)
    (hh:h ≤ F.length+1) (hj:j < i) (hi:i+1 ≤ L)
    (S:Sector A b L 0 (fun k=>(inputTape L (unary i)).getD k 0)) :
    iter (step .decision (some (code spec)) F) (cfg T 5 h (cell b (j+1)) A) 2=
      cfg T 5 h (cell b (j+2)) A := by
  have hd:= (S.cells (j+1) (by omega)).trans (unary_positive L i (j+1) (by omega) (by omega))
  have h0:=tick F T 5 h (cell b (j+1)) A (by decide) hh S.good
  rw [hd] at h0
  have h1:=tick F T 6 h (cell b (j+1)+1) A (by decide) hh S.good
  simp [action,moveHead,PCMRight.set_same] at h0 h1
  have hkeep:A.set (cell b (j+1)) 2=A:=by rw [←hd,PCMRight.set_same]
  rw [hkeep] at h0
  simp only [iter]
  rw [h0,h1]
  congr 1

theorem seek (F:Word) (T h b L i n:Nat) (A:List Nat)
    (hh:h ≤ F.length+1) (hn:n ≤ i) (hi:i+1 ≤ L)
    (S:Sector A b L 0 (fun k=>(inputTape L (unary i)).getD k 0)) :
    iter (step .decision (some (code spec)) F) (cfg T 5 h (cell b 1) A) (2*n)=
      cfg T 5 h (cell b (n+1)) A := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [show 2*(n+1)=2*n+2 by omega,iter_add,ih (by omega)]
    exact pass_pair F T h b L i n A hh (by omega) hi S

theorem grow_run (F:Word) (T h b L i:Nat) (A:List Nat)
    (hh:h ≤ F.length+1) (hi:i+1 ≤ L)
    (S:Sector A b L 0 (fun k=>(inputTape L (unary i)).getD k 0)) :
    iter (step .decision (some (code spec)) F) (cfg T 0 h b A) (2*i+6)=
      cfg T spec.q h (cell b (i+1)) (A.set (cell b (i+1)) 2) := by
  have h0:=start F T h b 5 A hh S.good (by decide)
  have h1:=seek F T h b L i i A hh (by omega) hi S
  have hd: A.getD (cell b (i+1)) 0=0:=(S.cells (i+1) hi).trans (unary_zero L i)
  have h2:=tick F T 5 h (cell b (i+1)) A (by decide) hh S.good
  rw [hd] at h2
  simp [action,moveHead,spec] at h2
  rw [show 2*i+6=(5+2*i)+1 by omega,iter,iter_add,h0]
  change step .decision (some (code spec)) F
    (iter (step .decision (some (code spec)) F) (cfg T 5 h (cell b 1) A) (2*i))=_
  rw [h1]
  exact h2

/-- Exact next unary word, with identical virtual origin flag and all
other cells unchanged. The original generated track contains i true bits;
the one actual physical write changes the next zero to digit true. -/
theorem unary_val (L i j:Nat) :
    (inputTape L (unary i)).getD j 0=(if 1 ≤ j∧j ≤ i then 2 else 0) := by
  cases j with
  | zero=>simp [inputTape]
  | succ j=>
    by_cases hj:j < i
    · have h:=unary_positive L i (j+1) (by omega) (by omega)
      simpa [show j+1 ≤ i by omega] using h
    · simp [inputTape,unary,PCMSearchBuffer.digit,List.getD_eq_getElem?_getD,
        List.getElem?_append_right,show i ≤ j by omega,show ¬j+1 ≤ i by omega]

theorem grow_sector (A:List Nat) (b L i:Nat) (hi:i+1 ≤ L)
    (S:Sector A b L 0 (fun k=>(inputTape L (unary i)).getD k 0)) :
    Sector (A.set (cell b (i+1)) 2) b L 0 (fun k=>(inputTape L (unary (i+1))).getD k 0) := by
  refine ⟨S.head,by simpa using S.room,?_,?_,?_,?_,set_good _ _ _ S.good (by decide)⟩
  · rw [setD_ne _ _ _ _ (by unfold cell;omega),S.left]
  · rw [show stop b L=flag b (L+1) by rfl,setD_ne _ _ _ _ (distinct_cell_flag _ _ _)]
    exact S.right
  · intro j hj;rw [setD_ne _ _ _ _ (distinct_cell_flag _ _ _),S.flags j hj]
  · intro j hj
    by_cases he:j=i+1
    · subst j
      rw [setD_same _ _ _ (by have:=S.room;unfold stop flag cell at *;omega),
        unary_positive _ _ _ (by omega) (by omega)]
    · rw [setD_ne _ _ _ _ (distinct_cells _ _ _ (Ne.symm he)),S.cells j hj,
        unary_val,unary_val]
      by_cases h:j ≤ i
      · simp [h,show j ≤ i+1 by omega]
      · simp [h,show ¬j ≤ i+1 by omega]

theorem grow_preserve (A:List Nat) (b L i b' L' h:Nat) (D:Nat→Nat)
    (hi:i+1 ≤ L) (S:Sector A b' L' h D)
    (disj:stop b L ≤ b' ∨ stop b' L' ≤ b) :
    Sector (A.set (cell b (i+1)) 2) b' L' h D := by
  have hn (j:Nat) (hj:b' ≤ j) (hj':j ≤ stop b' L') : cell b (i+1)≠j:=by
    unfold stop flag cell at *;omega
  refine ⟨S.head,by simpa using S.room,?_,?_,?_,?_,set_good _ _ _ S.good (by decide)⟩
  · rw [setD_ne _ _ _ _ (hn _ (by omega) (by unfold stop flag;omega)),S.left]
  · rw [setD_ne _ _ _ _ (hn _ (by unfold stop flag;omega) (by omega)),S.right]
  · intro j hj;rw [setD_ne _ _ _ _ (hn _ (by unfold flag;omega) (by unfold stop flag;omega)),S.flags j hj]
  · intro j hj;rw [setD_ne _ _ _ _ (hn _ (by unfold cell;omega) (by unfold stop flag cell;omega)),S.cells j hj]

#print axioms tick
#print axioms start
#print axioms unary_positive
#print axioms unary_zero
#print axioms pass_pair
#print axioms seek
#print axioms grow_run
#print axioms unary_val
#print axioms grow_sector
#print axioms grow_preserve
end ATG.PaperII.PCMTablesUnaryGrow
