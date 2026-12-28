import SilentProjection
/-! Actual native q+2 raw descriptor header emission from the original
unchanged input, preserving the prepared width and mode registers. -/
namespace ATG.PaperII.EmitHeader1438
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.UnaryHalve1349 (cfg scanned)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.StatusStrip1308 (tab_set put_same iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)
open ATG.PaperII.WidthRegister1341 (widthHeader header_true header_false)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def row (s a u v:Nat):Row:=
  if s=0 then (if a=0 then ⟨1,[u,v,2,1,1,0]⟩ else ⟨0,[u,v,0,1,1,0]⟩)
  else if s=1 then (if a=2 then ⟨1,[u,v,2,1,1,2]⟩ else if a=1 then ⟨2,[u,v,2,1,1,2]⟩ else ⟨5,[u,v,1,1,1,0]⟩)
  else if s=2 then ⟨3,[u,v,1,1,1,2]⟩
  else ⟨4,[u,v,1,1,1,1]⟩

def code:Code:=⟨4,(List.range 144).map (fun j=>row (j/36) (j%36/9) (j%9/3) (j%3))⟩

theorem legal:Legal .search code:=by
  refine ⟨by decide,by decide,?_⟩
  have h:code.rows.all (rowOK .search 4)=true:=by decide
  exact List.all_eq_true.mp h

def C (T s h:Nat) (f g:Nat→Nat) (o:Bits):Config:=out (cfg T s h 0 0 f g) o

theorem rule_exact (F:Bits) (T s h:Nat) (f g:Nat→Nat) (o:Bits) (hs:s<4) (hf:f 0<3) (hg:g 0<3):
    actualRule .search code F (C T s h f g o)=row s (inputSymbol F h) (f 0) (g 0):=by
  unfold actualRule
  have hscan:scannedWork .search (C T s h f g o)=[f 0,g 0]:=by change scannedWork .search (cfg T s h 0 0 f g)=[f 0,g 0];exact scanned T s h 0 0 f g (Nat.zero_le _) (Nat.zero_le _)
  rw [hscan]
  have hb:=inputSymbol_bound F h
  have he:rowIndex .search (C T s h f g o).state (inputSymbol F (C T s h f g o).inputHead) [f 0,g 0]=s*36+(inputSymbol F h*9+f 0*3+g 0):=by
    simp [C,cfg,out,rowIndex,scanCode,search_scans];omega
  rw [he]
  have hidx:s*36+(inputSymbol F h*9+f 0*3+g 0)<144:=by omega
  have hs':(s*36+(inputSymbol F h*9+f 0*3+g 0))/36=s:=by omega
  have ha:(inputSymbol F h*9+f 0*3+g 0)%36/9=inputSymbol F h:=by omega
  have hu:(s*36+(inputSymbol F h*9+f 0*3+g 0))%9/3=f 0:=by omega
  have hv:(s*36+(inputSymbol F h*9+f 0*3+g 0))%3=g 0:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hidx,hs',ha,hu,hv]

theorem step_exact (F:Bits) (T s h:Nat) (f g:Nat→Nat) (o:Bits) (hs:s<4) (hf:f 0<3) (hg:g 0<3):
    step .search (some code) F (C T s h f g o)=applyRow .search F (C T s h f g o) (row s (inputSymbol F h) (f 0) (g 0)):=by
  rw [step]
  change (if s<4 then _ else _)=_
  rw [if_pos hs,rule_exact _ _ _ _ _ _ _ hs hf hg]

theorem apply_hold (F:Bits) (T s h d mh a:Nat) (f g:Nat→Nat) (o:Bits):
    applyRow .search F (C T s h f g o) ⟨d,[f 0,g 0,mh,1,1,a]⟩=
      C T d (moveInput F.length h mh) f g (o++appendAction .search a):=by
  simp [applyRow,C,cfg,out,tapes,List.range_succ,tab_set _ _ _ _ (Nat.zero_le _),put_same,moveHead]

theorem rewind_step (F:Bits) (T h:Nat) (f g:Nat→Nat) (o:Bits) (hf:f 0<3) (hg:g 0<3) (hp:0<h) (hh:h≤F.length+1):
    step .search (some code) F (C T 0 h f g o)=C T 0 (h-1) f g o:=by
  rw [step_exact _ _ _ _ _ _ _ (by decide) hf hg]
  have ha:inputSymbol F h≠0:=by rw [ne_eq,RawRewind1413.symbol_origin];omega
  rw [show row 0 (inputSymbol F h) (f 0) (g 0)=⟨0,[f 0,g 0,0,1,1,0]⟩ by simp [row,ha],apply_hold]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right (show h-1≤F.length+1 by omega)]

theorem rewind_all (F:Bits) (T h k:Nat) (f g:Nat→Nat) (o:Bits) (hf:f 0<3) (hg:g 0<3) (hk:k≤h) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (C T 0 h f g o) k=C T 0 (h-k) f g o:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),rewind_step _ _ _ _ _ _ hf hg (by omega) (by omega)];congr 1

theorem origin (F:Bits) (T:Nat) (f g:Nat→Nat) (o:Bits) (hf:f 0<3) (hg:g 0<3):
    step .search (some code) F (C T 0 0 f g o)=C T 1 1 f g o:=by
  rw [step_exact _ _ _ _ _ _ _ (by decide) hf hg]
  rw [show row 0 (inputSymbol F 0) (f 0) (g 0)=⟨1,[f 0,g 0,2,1,1,0]⟩ by rfl,apply_hold]
  simp [moveInput,moveHead,appendAction]

theorem copy_step (D:Bits) (q k T:Nat) (f g:Nat→Nat) (o:Bits) (hf:f 0<3) (hg:g 0<3) (hk:k<q):
    step .search (some code) (widthHeader q++D) (C T 1 (k+1) f g o)=C T 1 (k+2) f g (o++[true]):=by
  rw [step_exact _ _ _ _ _ _ _ (by decide) hf hg,header_true D q k hk]
  rw [show row 1 2 (f 0) (g 0)=⟨1,[f 0,g 0,2,1,1,2]⟩ by rfl,apply_hold]
  have hh:k+2≤(widthHeader q++D).length+1:=by simp [widthHeader];omega
  have hm:k+1≤(widthHeader q).length+D.length:=by simp [widthHeader];omega
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh,Nat.min_eq_right hm]

theorem copy_all (D:Bits) (q k T:Nat) (f g:Nat→Nat) (o:Bits) (hf:f 0<3) (hg:g 0<3) (hk:k≤q):
    iterate (step .search (some code) (widthHeader q++D)) (C T 1 1 f g o) k=C T 1 (k+1) f g (o++List.replicate k true):=by
  induction k with
  | zero=>simp [iterate]
  | succ k ih=>
    rw [iterate,ih (by omega),copy_step _ _ _ _ _ _ _ hf hg (by omega)]
    rw [List.append_assoc,show [true]=List.replicate 1 true by rfl,List.replicate_append_replicate]

theorem delimiter (D:Bits) (q T:Nat) (f g:Nat→Nat) (o:Bits) (hf:f 0<3) (hg:g 0<3):
    step .search (some code) (widthHeader q++D) (C T 1 (q+1) f g o)=C T 2 (q+2) f g (o++[true]):=by
  rw [step_exact _ _ _ _ _ _ _ (by decide) hf hg,header_false D q]
  rw [show row 1 1 (f 0) (g 0)=⟨2,[f 0,g 0,2,1,1,2]⟩ by rfl,apply_hold]
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have hm:q+1≤(widthHeader q).length+D.length:=by simp [widthHeader]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh,Nat.min_eq_right hm]

theorem extra (D:Bits) (q T:Nat) (f g:Nat→Nat) (o:Bits) (hf:f 0<3) (hg:g 0<3):
    step .search (some code) (widthHeader q++D) (C T 2 (q+2) f g o)=C T 3 (q+2) f g (o++[true]):=by
  rw [step_exact _ _ _ _ _ _ _ (by decide) hf hg]
  rw [show row 2 (inputSymbol (widthHeader q++D) (q+2)) (f 0) (g 0)=⟨3,[f 0,g 0,1,1,1,2]⟩ by rfl,apply_hold]
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have hm:q+1≤(widthHeader q).length+D.length:=by simp [widthHeader]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh,Nat.min_eq_right hm]

theorem finish (D:Bits) (q T:Nat) (f g:Nat→Nat) (o:Bits) (hf:f 0<3) (hg:g 0<3):
    step .search (some code) (widthHeader q++D) (C T 3 (q+2) f g o)=C T 4 (q+2) f g (o++[false]):=by
  rw [step_exact _ _ _ _ _ _ _ (by decide) hf hg]
  rw [show row 3 (inputSymbol (widthHeader q++D) (q+2)) (f 0) (g 0)=⟨4,[f 0,g 0,1,1,1,1]⟩ by rfl,apply_hold]
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have hm:q+1≤(widthHeader q).length+D.length:=by simp [widthHeader]
  simp [moveInput,moveHead,appendAction,Nat.min_eq_right hh,Nat.min_eq_right hm]

theorem run (D:Bits) (q T:Nat) (f g:Nat→Nat) (o:Bits) (hf:f 0<3) (hg:g 0<3):
    iterate (step .search (some code) (widthHeader q++D)) (C T 0 (q+2) f g o) (2*q+6)=C T 4 (q+2) f g (o++widthHeader (q+2)):=by
  let G:=step .search (some code) (widthHeader q++D)
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have h0:iterate G (C T 0 (q+2) f g o) (q+2)=C T 0 0 f g o:=by simpa using rewind_all _ T (q+2) (q+2) f g o hf hg (Nat.le_refl _) hh
  have h1:iterate G (C T 0 0 f g o) 1=C T 1 1 f g o:=origin _ T f g o hf hg
  have h2:=copy_all D q q T f g o hf hg (Nat.le_refl _)
  have h3:iterate G (C T 1 (q+1) f g (o++List.replicate q true)) 1=C T 2 (q+2) f g ((o++List.replicate q true)++[true]):=delimiter D q T f g _ hf hg
  have h4:iterate G (C T 2 (q+2) f g ((o++List.replicate q true)++[true])) 1=C T 3 (q+2) f g (((o++List.replicate q true)++[true])++[true]):=extra D q T f g _ hf hg
  have h5:iterate G (C T 3 (q+2) f g (((o++List.replicate q true)++[true])++[true])) 1=C T 4 (q+2) f g ((((o++List.replicate q true)++[true])++[true])++[false]):=finish D q T f g _ hf hg
  change iterate G _ (2*q+6)=_
  rw [show 2*q+6=((((q+2+1)+q)+1)+1)+1 by omega,iterate_add,iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4,h5]
  unfold widthHeader
  rw [List.append_assoc,List.append_assoc,List.append_assoc]
  change C T 4 (q+2) f g (o++(List.replicate q true++[true,true,false]))=_
  rw [show [true,true,false]=List.replicate 2 true++[false] by rfl,←List.append_assoc (List.replicate q true) (List.replicate 2 true) [false],List.replicate_append_replicate]

#print axioms legal
#print axioms run
end ATG.PaperII.EmitHeader1438
