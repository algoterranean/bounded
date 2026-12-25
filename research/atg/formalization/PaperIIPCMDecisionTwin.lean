import PaperIIPCMBoolWord

/-! Generic finite-state native decision with two genuine independent read/write work
tapes and three unused blank work tapes. Each transition reads actual input
and actual selected work cells, writes only those cells, and independently
moves the three physical heads. Native row generation is fully checked. -/
namespace ATG.PaperII.PCMDecisionTwin
open PaperI.Native ATG.PaperII.Loader PCMEnum PCMClocked PCMKernelClosure
open PCMCutoff (iter iter_chain iter_add)

structure Action where
  dest : Nat
  inputMove : Nat
  write : Nat
  workMove : Nat
  write2 : Nat
  workMove2 : Nat

structure Spec where
  q : Nat
  action : Nat → Nat → Nat → Nat → Action
  pos : 0<q
  legal : ∀ s a w v, s<q → a<4 → w<3 → v<3 →
    (action s a w v).dest≤q+1 ∧ (action s a w v).inputMove<3 ∧
      (action s a w v).write<3 ∧ (action s a w v).workMove<3 ∧
      (action s a w v).write2<3 ∧ (action s a w v).workMove2<3

def row (P : Spec) (s a w v : Nat) : Row :=
  let r := P.action s a w v
  ⟨r.dest,[r.write,r.write2,0,0,0,r.inputMove,r.workMove,r.workMove2,1,1,1]⟩

def code (P : Spec) : Code :=
  ⟨P.q,(List.range (P.q*972)).map fun j => row P (j/972) ((j%972)/243) ((j%972)%243/81) (j%81/27)⟩

theorem row_legal (P : Spec) (s a w v : Nat) (hs : s<P.q) (ha : a<4) (hw : w<3) (hv : v<3) :
    rowOK .decision P.q (row P s a w v)=true := by
  obtain ⟨hd,hi,hwr,hm,hwr2,hm2⟩ := P.legal s a w v hs ha hw hv
  apply (rowOK_iff _ _ _).mpr
  simp [row,fields,hd,hi,hwr,hm,hwr2,hm2]

theorem code_legal (P : Spec) : Legal .decision (code P) := by
  refine ⟨P.pos,by simp [code,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  exact row_legal P _ _ _ _ (by have := List.mem_range.mp hj; omega) (by omega) (by omega) (by omega)

def cfg (T s h k l : Nat) (tape tape2 : List Nat) : Config :=
  ⟨s,h,[k,l,0,0,0],[tape,tape2,List.replicate (T+1) 0,List.replicate (T+1) 0,List.replicate (T+1) 0],[]⟩

theorem initial_cfg (P : Spec) (T : Nat) :
    initial .decision (some (code P)) T=cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0) := by
  have hne : (code P).rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    have hl := (code_legal P).2.1
    rw [he] at hl
    simp [code,decision_scans] at hl
    have := P.pos
    omega
  simp [initial,hne,cfg,tapes,List.replicate_succ]

theorem actual_row (P : Spec) (F : Word) (T s h k l : Nat) (tape tape2 : List Nat)
    (hs : s<P.q) (hw : tape.getD k 0<3) (hv : tape2.getD l 0<3) :
    actualRule .decision (code P) F (cfg T s h k l tape tape2)=
      row P s (inputSymbol F h) (tape.getD k 0) (tape2.getD l 0) := by
  let a := inputSymbol F h
  let w := tape.getD k 0
  let v := tape2.getD l 0
  have ha : a<4 := inputSymbol_bound _ _
  have hidx : s*972+a*243+w*81+v*27<P.q*972 := by omega
  have hscan : scannedWork .decision (cfg T s h k l tape tape2)=[w,v,0,0,0] := by
    simp [scannedWork,cfg,tapes,List.range_succ,w,v]
  unfold actualRule
  rw [hscan]
  simp only [cfg,rowIndex,decision_scans,scanCode,List.foldl_cons,List.foldl_nil,Nat.add_zero]
  rw [show 3*(3*(3*(3*(3*(inputSymbol F h)+w)+v)))=a*243+w*81+v*27 by omega]
  change (List.map (fun j => row P (j/972) (j%972/243) ((j%972)%243/81) (j%81/27))
    (List.range (P.q*972))).getD (s*972+(a*243+w*81+v*27)) _ = _
  have hidx' : s*972+(a*243+w*81+v*27)<P.q*972 := by omega
  have hd : (s*972+(a*243+w*81+v*27))/972=s := by omega
  have h1 : (s*972+(a*243+w*81+v*27))%972/243=a := by omega
  have h2 : (s*972+(a*243+w*81+v*27))%972%243/81=w := by omega
  have h3 : (s*972+(a*243+w*81+v*27))%81/27=v := by omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hidx',Option.map_some,Option.getD_some,hd,h1,h2,h3]
  rfl

theorem step_live (P : Spec) (F : Word) (T s h k l : Nat) (tape tape2 : List Nat)
    (hs : s<P.q) (hw : tape.getD k 0<3) (hv : tape2.getD l 0<3) :
    step .decision (some (code P)) F (cfg T s h k l tape tape2) =
      let r := P.action s (inputSymbol F h) (tape.getD k 0) (tape2.getD l 0)
      cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
        (tape.set k r.write) (tape2.set l r.write2) := by
  unfold step
  change (if s<P.q then applyRow .decision F _ (actualRule .decision _ _ _) else _) = _
  rw [if_pos hs,actual_row _ _ _ _ _ _ _ _ _ hs hw hv]
  simp [row,applyRow,cfg,tapes,List.range_succ,List.replicate_succ,moveHead,appendAction]

theorem frozen (P : Spec) (F : Word) (T s h k l : Nat) (tape tape2 : List Nat)
    (hs : P.q≤s) (n : Nat) :
    iter (step .decision (some (code P)) F) (cfg T s h k l tape tape2) n=cfg T s h k l tape tape2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter,ih]
    unfold step
    simp [code,cfg,show ¬s<P.q by omega]

def routine (P : Spec) (d : Nat) : Routine :=
  ⟨markedCode .decision (code P),List.replicate d false⟩

theorem routine_correct (P : Spec) (d : Nat) (F : Word) (t h k l : Nat) (tape tape2 : List Nat) (b : Bool)
    (bound : t≤(F.length+2)^(d+1))
    (run : iter (step .decision (some (code P)) F)
      (cfg ((F.length+2)^(d+1)) 0 0 0 0 (List.replicate ((F.length+2)^(d+1)+1) 0) (List.replicate ((F.length+2)^(d+1)+1) 0)) t =
        cfg ((F.length+2)^(d+1)) (if b then P.q else P.q+1) h k l tape tape2) :
    decisionValue (routine P d) (mark F)=b := by
  let T := (F.length+2)^(d+1)
  have hT : T=t+(T-t) := by dsimp [T] at *; omega
  have hterm : P.q≤(if b then P.q else P.q+1) := by cases b <;> simp
  have hend : iter (step .decision (some (code P)) F) (cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0)) T =
      cfg T (if b then P.q else P.q+1) h k l tape tape2 := by
    calc
      _ = iter (step .decision (some (code P)) F) (cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0)) (t+(T-t)) :=
        congrArg (iter (step .decision (some (code P)) F) (cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0))) hT
      _ = _ := by rw [iter_add,run,frozen _ _ _ _ _ _ _ _ _ hterm]
  rw [iter_chain] at hend
  have hp : parseMarked .decision (markedCode .decision (code P))=some (code P) :=
    serialize_exact _ _ (code_legal P)
  have hactual : actualLast .decision (routine P d).code (mark F) (routine P d).degree =
      some (code P,cfg T (if b then P.q else P.q+1) h k l tape tape2) := by
    simp only [routine,Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind,initial_cfg]
    exact congrArg (fun c => some (code P,c)) hend
  rw [decisionValue,hactual]
  have hq : (code P).q=P.q := rfl
  cases b <;> simp [cfg,hq]

#print axioms code_legal
#print axioms step_live
#print axioms routine_correct
end ATG.PaperII.PCMDecisionTwin
