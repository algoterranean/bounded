import PaperIIPCMTwoClockWrapper

/-! Generic finite-state native search with two genuine independent read/write work
tapes. Each transition reads actual input
and actual selected work cells, writes only those cells, and independently
moves the three physical heads. Native row generation is fully checked. -/
namespace ATG.PaperII.PCMSearchTwin
open PaperI.Native ATG.PaperII.Loader PCMEnum PCMClocked PCMKernelClosure
open PCMCutoff (iter iter_chain iter_add)

structure Action where
  dest : Nat
  inputMove : Nat
  write : Nat
  workMove : Nat
  write2 : Nat
  workMove2 : Nat
  out : Nat

structure Spec where
  q : Nat
  action : Nat → Nat → Nat → Nat → Action
  pos : 0<q
  legal : ∀ s a w v, s<q → a<4 → w<3 → v<3 →
    (action s a w v).dest≤q+1 ∧ (action s a w v).inputMove<3 ∧
      (action s a w v).write<3 ∧ (action s a w v).workMove<3 ∧
      (action s a w v).write2<3 ∧ (action s a w v).workMove2<3 ∧ (action s a w v).out<3

def row (P : Spec) (s a w v : Nat) : Row :=
  let r := P.action s a w v
  ⟨r.dest,[r.write,r.write2,r.inputMove,r.workMove,r.workMove2,r.out]⟩

def code (P : Spec) : Code :=
  ⟨P.q,(List.range (P.q*36)).map fun j => row P (j/36) ((j%36)/9) (j%9/3) (j%3)⟩

theorem row_legal (P : Spec) (s a w v : Nat) (hs : s<P.q) (ha : a<4) (hw : w<3) (hv : v<3) :
    rowOK .search P.q (row P s a w v)=true := by
  obtain ⟨hd,hi,hwr,hm,hwr2,hm2,ho⟩ := P.legal s a w v hs ha hw hv
  apply (rowOK_iff _ _ _).mpr
  simp [row,fields,hd,hi,hwr,hm,hwr2,hm2,ho]

theorem code_legal (P : Spec) : Legal .search (code P) := by
  refine ⟨P.pos,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  exact row_legal P _ _ _ _ (by have := List.mem_range.mp hj; omega) (by omega) (by omega) (by omega)

def cfg (_T s h k l : Nat) (tape tape2 : List Nat) (out : Word) : Config :=
  ⟨s,h,[k,l],[tape,tape2],out⟩

theorem initial_cfg (P : Spec) (T : Nat) :
    initial .search (some (code P)) T=cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0) [] := by
  have hne : (code P).rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    have hl := (code_legal P).2.1
    rw [he] at hl
    simp [code,search_scans] at hl
    have := P.pos
    omega
  simp [initial,hne,cfg,tapes,List.replicate_succ]

theorem actual_row (P : Spec) (F : Word) (T s h k l : Nat) (tape tape2 : List Nat) (out : Word)
    (hs : s<P.q) (hw : tape.getD k 0<3) (hv : tape2.getD l 0<3) :
    actualRule .search (code P) F (cfg T s h k l tape tape2 out)=
      row P s (inputSymbol F h) (tape.getD k 0) (tape2.getD l 0) := by
  let a := inputSymbol F h
  let w := tape.getD k 0
  let v := tape2.getD l 0
  have ha : a<4 := inputSymbol_bound _ _
  have hidx : s*36+a*9+w*3+v<P.q*36 := by omega
  have hscan : scannedWork .search (cfg T s h k l tape tape2 out)=[w,v] := by
    simp [scannedWork,cfg,tapes,List.range_succ,w,v]
  unfold actualRule
  rw [hscan]
  simp only [cfg,rowIndex,search_scans,scanCode,List.foldl_cons,List.foldl_nil]
  rw [show 3*(3*(inputSymbol F h)+w)+v=a*9+w*3+v by omega]
  change (List.map (fun j => row P (j/36) (j%36/9) (j%9/3) (j%3))
    (List.range (P.q*36))).getD (s*36+(a*9+w*3+v)) _ = _
  have hidx' : s*36+(a*9+w*3+v)<P.q*36 := by omega
  have hd : (s*36+(a*9+w*3+v))/36=s := by omega
  have h1 : (s*36+(a*9+w*3+v))%36/9=a := by omega
  have h2 : (s*36+(a*9+w*3+v))%9/3=w := by omega
  have h3 : (s*36+(a*9+w*3+v))%3=v := by omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hidx',Option.map_some,Option.getD_some,hd,h1,h2,h3]
  rfl

theorem step_live (P : Spec) (F : Word) (T s h k l : Nat) (tape tape2 : List Nat) (out : Word)
    (hs : s<P.q) (hw : tape.getD k 0<3) (hv : tape2.getD l 0<3) :
    step .search (some (code P)) F (cfg T s h k l tape tape2 out) =
      let r := P.action s (inputSymbol F h) (tape.getD k 0) (tape2.getD l 0)
      cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
        (tape.set k r.write) (tape2.set l r.write2) (out++appendAction .search r.out) := by
  unfold step
  change (if s<P.q then applyRow .search F _ (actualRule .search _ _ _) else _) = _
  rw [if_pos hs,actual_row _ _ _ _ _ _ _ _ _ _ hs hw hv]
  simp [row,applyRow,cfg,tapes,List.range_succ,moveHead]

theorem frozen (P : Spec) (F : Word) (T s h k l : Nat) (tape tape2 : List Nat) (out : Word)
    (hs : P.q≤s) (n : Nat) :
    iter (step .search (some (code P)) F) (cfg T s h k l tape tape2 out) n=cfg T s h k l tape tape2 out := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter,ih]
    unfold step
    simp [code,cfg,show ¬s<P.q by omega]

def routine (P : Spec) (d : Nat) : Routine :=
  ⟨markedCode .search (code P),List.replicate d false⟩

#print axioms code_legal
#print axioms step_live
end ATG.PaperII.PCMSearchTwin
