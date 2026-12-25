import PaperIIPCMIdentity

/-! A concrete compiler of arbitrary finite-state two-way input
transducers with at most one output bit per elementary move, and
unused work tapes. It emits the actual 36-row-per-state native search
table, preserves physical input-head moves and append-only output,
and proves the complete full-clock evaluator result. -/
namespace ATG.PaperII.PCMStreaming
open PaperI.Native ATG.PaperII.Loader PCMEnum PCMClocked PCMKernelClosure
open PCMCutoff (iter iter_chain iter_add)
open PCMIdentity (cfg)

structure Action where
  dest : Nat
  move : Nat
  out : Nat

structure Spec where
  q : Nat
  action : Nat → Nat → Action
  pos : 0<q
  legal : ∀ s a, s<q → a<4 →
    (action s a).dest≤q+1 ∧ (action s a).move<3 ∧ (action s a).out<3

def row (P : Spec) (s a : Nat) : Row :=
  let r := P.action s a
  ⟨r.dest,[0,0,r.move,1,1,r.out]⟩

def code (P : Spec) : Code :=
  ⟨P.q,(List.range (P.q*36)).map fun j => row P (j/36) ((j%36)/9)⟩

theorem row_legal (P : Spec) (s a : Nat) (hs : s<P.q) (ha : a<4) :
    rowOK .search P.q (row P s a)=true := by
  obtain ⟨hd,hm,ho⟩ := P.legal s a hs ha
  apply (rowOK_iff _ _ _).mpr
  simp [row,fields,hd,hm,ho]

theorem code_legal (P : Spec) : Legal .search (code P) := by
  refine ⟨P.pos,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  exact row_legal P _ _ (by have := List.mem_range.mp hj; omega) (by omega)

theorem initial_cfg (P : Spec) (T : Nat) : initial .search (some (code P)) T=cfg T 0 0 [] := by
  have hne : (code P).rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    have hl:=(code_legal P).2.1
    rw [he] at hl
    simp [code,search_scans] at hl
    have := P.pos
    omega
  simp [initial,hne,cfg,tapes,List.replicate_succ]

theorem actual_row (P : Spec) (F : Word) (T s h : Nat) (out : Word) (hs : s<P.q) :
    actualRule .search (code P) F (cfg T s h out)=row P s (inputSymbol F h) := by
  let a := inputSymbol F h
  have ha : a<4 := inputSymbol_bound _ _
  have hidx : s*36+a*9<P.q*36 := by omega
  have hw : scannedWork .search (cfg T s h out)=[0,0] := by
    simp [scannedWork,cfg,tapes,List.range_succ]
  unfold actualRule
  rw [hw]
  simp only [cfg,rowIndex,search_scans,scanCode,List.foldl_cons,List.foldl_nil,Nat.add_zero]
  rw [show 3*(3*(inputSymbol F h))=a*9 by omega]
  change (List.map (fun j => row P (j/36) (j%36/9)) (List.range (P.q*36))).getD
    (s*36+a*9) _ = _
  have hdiv : (s*36+a*9)/36=s := by omega
  have hmod : a*9%36/9=a := by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_range hidx,hdiv,hmod,a]

theorem step_live (P : Spec) (F : Word) (T s h : Nat) (out : Word) (hs : s<P.q) :
    step .search (some (code P)) F (cfg T s h out) =
      let r := P.action s (inputSymbol F h)
      cfg T r.dest (moveInput F.length h r.move) (out++appendAction .search r.out) := by
  unfold step
  change (if s<P.q then applyRow .search F _ (actualRule .search _ _ _) else _) = _
  rw [if_pos hs,actual_row _ _ _ _ _ _ hs]
  simp [row,applyRow,cfg,tapes,List.range_succ,List.replicate_succ,moveHead]

theorem frozen (P : Spec) (F : Word) (T s h : Nat) (out : Word)
    (hs : P.q≤s) (n : Nat) :
    iter (step .search (some (code P)) F) (cfg T s h out) n=cfg T s h out := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter,ih]
    unfold step
    simp [code,cfg,show ¬s<P.q by omega]

def routine (P : Spec) (d : Nat) : Routine :=
  ⟨markedCode .search (code P),List.replicate d false⟩

theorem routine_correct (P : Spec) (d : Nat) (F out : Word) (t h : Nat)
    (bound : t≤(F.length+2)^(d+1))
    (run : iter (step .search (some (code P)) F)
      (cfg ((F.length+2)^(d+1)) 0 0 []) t =
        cfg ((F.length+2)^(d+1)) P.q h (mark out)) :
    searchValue (routine P d) (mark F)=mark out := by
  let T := (F.length+2)^(d+1)
  have hT : T=t+(T-t) := by dsimp [T] at *; omega
  have hend : iter (step .search (some (code P)) F) (cfg T 0 0 []) T =
      cfg T P.q h (mark out) := by
    calc
      _ = iter (step .search (some (code P)) F) (cfg T 0 0 []) (t+(T-t)) := congrArg (iter (step .search (some (code P)) F) (cfg T 0 0 [])) hT
      _ = _ := by rw [iter_add,run,frozen _ _ _ _ _ _ (by omega)]
  rw [iter_chain] at hend
  have hp : parseMarked .search (markedCode .search (code P))=some (code P) :=
    serialize_exact _ _ (code_legal P)
  have hactual : actualLast .search (routine P d).code (mark F) (routine P d).degree =
      some (code P,cfg T P.q h (mark out)) := by
    simp only [routine,Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind,initial_cfg]
    exact congrArg (fun c => some (code P,c)) hend
  rw [searchValue,hactual]
  have hq : (code P).q=P.q := rfl
  simp [cfg,hq]

#print axioms code_legal
#print axioms step_live
#print axioms routine_correct
end ATG.PaperII.PCMStreaming
