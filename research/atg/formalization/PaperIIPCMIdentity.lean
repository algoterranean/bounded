import PaperIIPCMKernelClosure

/-! Actual native search copy transducer, degree one. Encoded output
is mark(raw input), so it supplies the identity kernel without a
programming-closure assumption. -/
namespace ATG.PaperII.PCMIdentity
open PaperI.Native ATG.PaperII.Loader PCMEnum PCMClocked PCMKernelClosure
open PCMCutoff (iter iter_chain)

def row (a : Nat) : Row :=
  if a=3 then ⟨1,[0,0,1,1,1,2]⟩
  else ⟨0,[0,0,2,1,1,a]⟩

def code : Code :=
  ⟨1,(List.range 36).map fun j => row (j/9)⟩

theorem row_legal (a : Nat) (ha : a<4) : rowOK .search 1 (row a)=true := by
  unfold row
  split
  · decide
  · rename_i hn
    apply (rowOK_iff _ _ _).mpr
    simp [fields]
    omega

theorem code_legal : Legal .search code := by
  refine ⟨Nat.one_pos,?_,?_⟩
  · simp only [code,List.length_map,List.length_range,search_scans,Nat.one_mul]
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact row_legal (j/9) (by have := List.mem_range.mp hj; omega)

def cfg (T s h : Nat) (out : Word) : Config :=
  ⟨s,h,[0,0],[List.replicate (T+1) 0,List.replicate (T+1) 0],out⟩

theorem initial_cfg (T : Nat) : initial .search (some code) T=cfg T 0 0 [] := by
  have hne : code.rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    have hl:=code_legal.2.1
    rw [he] at hl
    simp [code,search_scans] at hl
  simp [initial,hne,cfg,tapes,List.replicate_succ]

theorem actual_row (F : Word) (T h : Nat) (out : Word) :
    actualRule .search code F (cfg T 0 h out)=row (inputSymbol F h) := by
  let a := inputSymbol F h
  have ha : a<4 := inputSymbol_bound _ _
  have hidx : a*9<36 := by omega
  have hw : scannedWork .search (cfg T 0 h out)=[0,0] := by
    simp [scannedWork,cfg,tapes,List.range_succ]
  unfold actualRule
  rw [hw]
  simp only [cfg,rowIndex,search_scans,scanCode,List.foldl_cons,List.foldl_nil,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  rw [show 3*(3*(inputSymbol F h))=9*a by omega]
  change (List.map (fun j => row (j/9)) (List.range 36)).getD (9*a) _ = row a
  have hi : 9*a<36 := by omega
  have hdiv : (9*a)/9=a := by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_range hi,hdiv]

theorem step_start (F : Word) (T : Nat) :
    step .search (some code) F (cfg T 0 0 []) = cfg T 0 1 [] := by
  unfold step
  change (if 0<1 then applyRow .search F _ (actualRule .search code F _) else _) = _
  rw [if_pos Nat.one_pos,actual_row]
  simp [inputSymbol,row,applyRow,cfg,tapes,moveInput,moveHead,appendAction,List.range_succ,List.replicate_succ]

theorem step_bit (F : Word) (T i : Nat) (hi:i<F.length) :
    step .search (some code) F (cfg T 0 (i+1) (F.take i)) =
      cfg T 0 (i+2) (F.take (i+1)) := by
  have ha : inputSymbol F (i+1) = bitNat F[i]+1 := by
    simp [inputSymbol,show i+1≤F.length by omega,List.getD_eq_getElem?_getD,hi]
  unfold step
  change (if 0<1 then applyRow .search F _ (actualRule .search code F _) else _) = _
  rw [if_pos Nat.one_pos,actual_row,ha]
  cases hb : F[i] <;>
    simp [hb,bitNat,row,applyRow,cfg,tapes,moveInput,moveHead,appendAction,List.range_succ,List.replicate_succ,
      Nat.min_eq_right (show i+1≤F.length by omega),List.take_succ_eq_append_getElem,hi]

theorem step_end (F : Word) (T : Nat) :
    step .search (some code) F (cfg T 0 (F.length+1) F) =
      cfg T 1 (F.length+1) (mark F) := by
  unfold step
  change (if 0<1 then applyRow .search F _ (actualRule .search code F _) else _) = _
  rw [if_pos Nat.one_pos,actual_row]
  simp [inputSymbol,row,applyRow,cfg,tapes,moveInput,moveHead,appendAction,List.range_succ,List.replicate_succ,mark]

theorem scan (F : Word) (T i : Nat) (hi:i≤F.length) :
    iter (step .search (some code) F) (cfg T 0 0 []) (i+1) =
      cfg T 0 (i+1) (F.take i) := by
  induction i with
  | zero => simpa [iter] using step_start F T
  | succ i ih =>
    rw [iter,ih (by omega)]
    exact step_bit F T i (by omega)

def identityRoutine : Routine := ⟨markedCode .search code,[]⟩

theorem identity_correct (F : Word) :
    searchValue identityRoutine (mark F)=mark F := by
  have hp : parseMarked .search (markedCode .search code)=some code :=
    serialize_exact _ _ code_legal
  have hh : iter (step .search (some code) F) (cfg (F.length+2) 0 0 []) (F.length+2) =
      cfg (F.length+2) 1 (F.length+1) (mark F) := by
    rw [iter,scan _ _ _ (by omega),List.take_length]
    exact step_end F _
  rw [iter_chain] at hh
  have hactual : actualLast .search (markedCode .search code) (mark F) 1 = some (code,cfg (F.length+2) 1 (F.length+1) (mark F)) := by
    simp only [actualLast,hp,unmark_mark,Nat.pow_one,Bind.bind,Option.bind,initial_cfg,hh]
  have hactual' : actualLast .search identityRoutine.code (mark F) identityRoutine.degree = some (code,cfg (F.length+2) 1 (F.length+1) (mark F)) := hactual
  rw [searchValue,hactual']
  have hq : code.q=1 := rfl
  simp [cfg,hq]

theorem identity_rep : WRep id := ⟨identityRoutine,fun x => identity_correct x⟩

#print axioms code_legal
#print axioms step_bit
#print axioms identity_correct
#print axioms identity_rep
end ATG.PaperII.PCMIdentity
