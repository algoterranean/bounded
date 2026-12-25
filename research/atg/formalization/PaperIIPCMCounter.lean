import PaperIIPCMStreaming

/-! Generic finite-state native search with one genuine read/write work
tape and one unused blank work tape. Each transition reads actual input
and actual selected work cell, writes only that cell, and independently
moves both physical heads. Native row generation is fully checked. -/
namespace ATG.PaperII.PCMCounter
open PaperI.Native ATG.PaperII.Loader PCMEnum PCMClocked PCMKernelClosure
open PCMCutoff (iter iter_chain iter_add)

structure Action where
  dest : Nat
  inputMove : Nat
  write : Nat
  workMove : Nat
  out : Nat

structure Spec where
  q : Nat
  action : Nat → Nat → Nat → Action
  pos : 0<q
  legal : ∀ s a w, s<q → a<4 → w<3 →
    (action s a w).dest≤q+1 ∧ (action s a w).inputMove<3 ∧
      (action s a w).write<3 ∧ (action s a w).workMove<3 ∧ (action s a w).out<3

def row (P : Spec) (s a w : Nat) : Row :=
  let r := P.action s a w
  ⟨r.dest,[r.write,0,r.inputMove,r.workMove,1,r.out]⟩

def code (P : Spec) : Code :=
  ⟨P.q,(List.range (P.q*36)).map fun j => row P (j/36) ((j%36)/9) ((j%36)%9/3)⟩

theorem row_legal (P : Spec) (s a w : Nat) (hs : s<P.q) (ha : a<4) (hw : w<3) :
    rowOK .search P.q (row P s a w)=true := by
  obtain ⟨hd,hi,hwr,hm,ho⟩ := P.legal s a w hs ha hw
  apply (rowOK_iff _ _ _).mpr
  simp [row,fields,hd,hi,hwr,hm,ho]

theorem code_legal (P : Spec) : Legal .search (code P) := by
  refine ⟨P.pos,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  exact row_legal P _ _ _ (by have := List.mem_range.mp hj; omega) (by omega) (by omega)

def cfg (T s h k : Nat) (tape : List Nat) (out : Word) : Config :=
  ⟨s,h,[k,0],[tape,List.replicate (T+1) 0],out⟩

theorem initial_cfg (P : Spec) (T : Nat) :
    initial .search (some (code P)) T=cfg T 0 0 0 (List.replicate (T+1) 0) [] := by
  have hne : (code P).rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    have hl := (code_legal P).2.1
    rw [he] at hl
    simp [code,search_scans] at hl
    have := P.pos
    omega
  simp [initial,hne,cfg,tapes,List.replicate_succ]

theorem actual_row (P : Spec) (F : Word) (T s h k : Nat) (tape : List Nat) (out : Word)
    (hs : s<P.q) (hw : tape.getD k 0<3) :
    actualRule .search (code P) F (cfg T s h k tape out)=
      row P s (inputSymbol F h) (tape.getD k 0) := by
  let a := inputSymbol F h
  let w := tape.getD k 0
  have ha : a<4 := inputSymbol_bound _ _
  have hidx : s*36+a*9+w*3<P.q*36 := by omega
  have hscan : scannedWork .search (cfg T s h k tape out)=[w,0] := by
    simp [scannedWork,cfg,tapes,List.range_succ,w]
  unfold actualRule
  rw [hscan]
  simp only [cfg,rowIndex,search_scans,scanCode,List.foldl_cons,List.foldl_nil,Nat.add_zero]
  rw [show 3*(3*(inputSymbol F h)+w)=a*9+w*3 by omega]
  change (List.map (fun j => row P (j/36) (j%36/9) ((j%36)%9/3))
    (List.range (P.q*36))).getD (s*36+(a*9+w*3)) _ = _
  have hidx' : s*36+(a*9+w*3)<P.q*36 := by omega
  have hd : (s*36+(a*9+w*3))/36=s := by omega
  have h1 : (s*36+(a*9+w*3))%36/9=a := by omega
  have h2 : (s*36+(a*9+w*3))%36%9/3=w := by omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hidx',Option.map_some,Option.getD_some,hd,h1,h2]
  rfl

theorem step_live (P : Spec) (F : Word) (T s h k : Nat) (tape : List Nat) (out : Word)
    (hs : s<P.q) (hw : tape.getD k 0<3) :
    step .search (some (code P)) F (cfg T s h k tape out) =
      let r := P.action s (inputSymbol F h) (tape.getD k 0)
      cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove)
        (tape.set k r.write) (out++appendAction .search r.out) := by
  unfold step
  change (if s<P.q then applyRow .search F _ (actualRule .search _ _ _) else _) = _
  rw [if_pos hs,actual_row _ _ _ _ _ _ _ _ hs hw]
  simp [row,applyRow,cfg,tapes,List.range_succ,List.replicate_succ,moveHead]

theorem frozen (P : Spec) (F : Word) (T s h k : Nat) (tape : List Nat) (out : Word)
    (hs : P.q≤s) (n : Nat) :
    iter (step .search (some (code P)) F) (cfg T s h k tape out) n=cfg T s h k tape out := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter,ih]
    unfold step
    simp [code,cfg,show ¬s<P.q by omega]

def routine (P : Spec) (d : Nat) : Routine :=
  ⟨markedCode .search (code P),List.replicate d false⟩

theorem routine_correct (P : Spec) (d : Nat) (F out : Word) (t h k : Nat) (tape : List Nat)
    (bound : t≤(F.length+2)^(d+1))
    (run : iter (step .search (some (code P)) F)
      (cfg ((F.length+2)^(d+1)) 0 0 0 (List.replicate ((F.length+2)^(d+1)+1) 0) []) t =
        cfg ((F.length+2)^(d+1)) P.q h k tape (mark out)) :
    searchValue (routine P d) (mark F)=mark out := by
  let T := (F.length+2)^(d+1)
  have hT : T=t+(T-t) := by dsimp [T] at *; omega
  have hend : iter (step .search (some (code P)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) []) T =
      cfg T P.q h k tape (mark out) := by
    calc
      _ = iter (step .search (some (code P)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) []) (t+(T-t)) :=
        congrArg (iter (step .search (some (code P)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) [])) hT
      _ = _ := by rw [iter_add,run,frozen _ _ _ _ _ _ _ _ (by omega)]
  rw [iter_chain] at hend
  have hp : parseMarked .search (markedCode .search (code P))=some (code P) :=
    serialize_exact _ _ (code_legal P)
  have hactual : actualLast .search (routine P d).code (mark F) (routine P d).degree =
      some (code P,cfg T P.q h k tape (mark out)) := by
    simp only [routine,Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind,initial_cfg]
    exact congrArg (fun c => some (code P,c)) hend
  rw [searchValue,hactual]
  have hq : (code P).q=P.q := rfl
  simp [cfg,hq]

#print axioms code_legal
#print axioms step_live
#print axioms routine_correct
end ATG.PaperII.PCMCounter
