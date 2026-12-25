import PaperIIPCMPolynomialClock

/-! Full physical five-work native decision compiler. The transition table
may use every genuine scanned trit and independently write/move every
physical work head. No hidden scalar arithmetic or other tapes. -/
namespace ATG.PaperII.PCMDecisionFull
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure
open PCMCutoff (iter iter_add iter_chain)
open ATG.PaperII.Loader

structure Action where
  dest : Nat
  inputMove : Nat
  write1 : Nat
  move1 : Nat
  write2 : Nat
  move2 : Nat
  write3 : Nat
  move3 : Nat
  write4 : Nat
  move4 : Nat
  write5 : Nat
  move5 : Nat

structure Spec where
  q : Nat
  action : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Action
  pos : 0<q
  legal : ∀ s a w v x y z, s<q → a<4 → w<3 → v<3 → x<3 → y<3 → z<3 →
    (action s a w v x y z).dest≤q+1 ∧ (action s a w v x y z).inputMove<3 ∧
    (action s a w v x y z).write1<3 ∧ (action s a w v x y z).move1<3 ∧
    (action s a w v x y z).write2<3 ∧ (action s a w v x y z).move2<3 ∧
    (action s a w v x y z).write3<3 ∧ (action s a w v x y z).move3<3 ∧
    (action s a w v x y z).write4<3 ∧ (action s a w v x y z).move4<3 ∧
    (action s a w v x y z).write5<3 ∧ (action s a w v x y z).move5<3

def row (P : Spec) (s a w v x y z : Nat) : Row :=
  let r:=P.action s a w v x y z
  ⟨r.dest,[r.write1,r.write2,r.write3,r.write4,r.write5,r.inputMove,r.move1,r.move2,r.move3,r.move4,r.move5]⟩

def code (P : Spec) : Code :=
  ⟨P.q,(List.range (P.q*972)).map fun j=>row P (j/972) ((j%972)/243) (j%243/81) (j%81/27) (j%27/9) (j%9/3) (j%3)⟩

theorem row_legal (P : Spec) (s a w v x y z : Nat) (hs:s<P.q) (ha:a<4) (hw:w<3) (hv:v<3) (hx:x<3) (hy:y<3) (hz:z<3) :
    rowOK .decision P.q (row P s a w v x y z)=true := by
  obtain ⟨hd,hi,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=P.legal s a w v x y z hs ha hw hv hx hy hz
  apply (rowOK_iff _ _ _).mpr
  simp [row,fields,hd,hi,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

theorem code_legal (P : Spec) : Legal .decision (code P) := by
  refine ⟨P.pos,by simp [code,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  exact row_legal P _ _ _ _ _ _ _ (by have := List.mem_range.mp hj;omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

def cfg (s h k l m n p : Nat) (A B C D E : List Nat) : Config :=
  ⟨s,h,[k,l,m,n,p],[A,B,C,D,E],[]⟩

theorem initial_cfg (P : Spec) (T : Nat) :
    initial .decision (some (code P)) T=
      cfg 0 0 0 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0)
        (List.replicate (T+1) 0) (List.replicate (T+1) 0) (List.replicate (T+1) 0) := by
  have hne : (code P).rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro h
    have hl:=(code_legal P).2.1
    rw [h] at hl
    simp [code,decision_scans] at hl
    have := P.pos
    omega
  simp [cfg,initial,hne,tapes,List.replicate_succ]

theorem actual_row (P : Spec) (F : Word) (s h k l m n p : Nat) (A B C D E : List Nat)
    (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) (hx:C.getD m 0<3) (hy:D.getD n 0<3) (hz:E.getD p 0<3) :
    actualRule .decision (code P) F (cfg s h k l m n p A B C D E)=
      row P s (inputSymbol F h) (A.getD k 0) (B.getD l 0) (C.getD m 0) (D.getD n 0) (E.getD p 0) := by
  let a:=inputSymbol F h
  let w:=A.getD k 0
  let v:=B.getD l 0
  let x:=C.getD m 0
  let y:=D.getD n 0
  let z:=E.getD p 0
  have ha : a<4:=inputSymbol_bound _ _
  have hs' : scannedWork .decision (cfg s h k l m n p A B C D E)=[w,v,x,y,z] := by
    simp [scannedWork,cfg,tapes,List.range_succ,w,v,x,y,z]
  unfold actualRule
  rw [hs']
  simp only [cfg,rowIndex,decision_scans,scanCode,List.foldl_cons,List.foldl_nil]
  rw [show 3*(3*(3*(3*(3*(inputSymbol F h)+w)+v)+x)+y)+z=a*243+w*81+v*27+x*9+y*3+z by omega]
  change (List.map (fun j=>row P (j/972) (j%972/243) (j%243/81) (j%81/27) (j%27/9) (j%9/3) (j%3)) (List.range (P.q*972))).getD
    (s*972+(a*243+w*81+v*27+x*9+y*3+z)) _=_
  let j:=s*972+(a*243+w*81+v*27+x*9+y*3+z)
  have hj : j<P.q*972 := by dsimp [j];omega
  have h0 : j/972=s := by dsimp [j];omega
  have h1 : j%972/243=a := by dsimp [j];omega
  have h2 : j%243/81=w := by dsimp [j];omega
  have h3 : j%81/27=v := by dsimp [j];omega
  have h4 : j%27/9=x := by dsimp [j];omega
  have h5 : j%9/3=y := by dsimp [j];omega
  have h6 : j%3=z := by dsimp [j];omega
  change (List.map (fun j=>row P (j/972) (j%972/243) (j%243/81) (j%81/27) (j%27/9) (j%9/3) (j%3)) (List.range (P.q*972))).getD j _=_
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some,h0,h1,h2,h3,h4,h5,h6]
  rfl

theorem step_live (P : Spec) (F : Word) (s h k l m n p : Nat) (A B C D E : List Nat)
    (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) (hx:C.getD m 0<3) (hy:D.getD n 0<3) (hz:E.getD p 0<3) :
    step .decision (some (code P)) F (cfg s h k l m n p A B C D E)=
      let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0) (C.getD m 0) (D.getD n 0) (E.getD p 0)
      cfg r.dest (moveInput F.length h r.inputMove)
        (moveHead k r.move1) (moveHead l r.move2) (moveHead m r.move3) (moveHead n r.move4) (moveHead p r.move5)
        (A.set k r.write1) (B.set l r.write2) (C.set m r.write3) (D.set n r.write4) (E.set p r.write5) := by
  unfold step
  change (if s<P.q then applyRow .decision F _ (actualRule .decision _ _ _) else _) = _
  rw [if_pos hs,actual_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hw hv hx hy hz]
  simp [row,applyRow,cfg,tapes,List.range_succ,moveHead,appendAction]

#print axioms code_legal
#print axioms step_live
end ATG.PaperII.PCMDecisionFull
