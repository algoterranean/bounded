import PaperIISourceReducedClosure
/-! A generic finite-control native SEARCH compiler with both genuine
work tapes, actual input head and append-only physical output.
This is the search counterpart of the decision-twin compiler. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace ATG.PaperII.SourceSearchTwin
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer
abbrev Bits := PaperI.Native.Bits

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
  action : Nat→Nat→Nat→Nat→Action
  pos : 0<q
  legal : ∀ s a w v,s<q→a<4→w<3→v<3→
    let r:=action s a w v
    r.dest≤q+1 ∧ r.inputMove<3 ∧ r.write<3 ∧ r.workMove<3 ∧
      r.write2<3 ∧ r.workMove2<3 ∧ r.out<3

def row (P : Spec) (s a w v : Nat) : Row :=
  let r:=P.action s a w v
  ⟨r.dest,[r.write,r.write2,r.inputMove,r.workMove,r.workMove2,r.out]⟩

def code (P : Spec) : Code :=
  ⟨P.q,(List.range (P.q*36)).map (fun i=>row P (i/36) (i%36/9) (i%9/3) (i%3))⟩

theorem row_legal (P : Spec) (s a w v : Nat) (hs:s<P.q) (ha:a<4) (hw:w<3) (hv:v<3) :
    rowOK .search P.q (row P s a w v)=true := by
  obtain ⟨hd,hi,h1,h2,h3,h4,h5⟩:=P.legal s a w v hs ha hw hv
  apply (rowOK_iff _ _ _).mpr
  simp [row,fields,hd,hi,h1,h2,h3,h4,h5]

theorem code_legal (P : Spec) : Legal .search (code P) := by
  refine ⟨P.pos,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hr
  have h:=List.mem_range.mp hi
  exact row_legal P _ _ _ _ (by omega) (by omega) (by omega) (by omega)

def cfg (s h k l : Nat) (A B : List Nat) (w : Bits) : Config :=
  ⟨s,h,[k,l],[A,B],w⟩

theorem initial_cfg (P : Spec) (T : Nat) :
    initial .search (some (code P)) T=
      cfg 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0) [] := by
  simp [initial,SourceOutputRoutine.nonempty (code_legal P),cfg,tapes,List.replicate_succ]

theorem actual_row (P : Spec) (F : Bits) (s h k l : Nat) (A B : List Nat) (o : Bits)
    (hs:s<P.q) (hv:A.getD k 0<3) (hw:B.getD l 0<3) :
    actualRule .search (code P) F (cfg s h k l A B o)=
      row P s (inputSymbol F h) (A.getD k 0) (B.getD l 0) := by
  let a:=inputSymbol F h
  let w:=A.getD k 0
  let v:=B.getD l 0
  let j:=s*36+9*a+3*w+v
  have ha:=inputSymbol_bound F h
  have hj:j<P.q*36:=by dsimp [j,a,w,v];omega
  have hd:j/36=s:=by dsimp [j,a,w,v];omega
  have h1:j%36/9=a:=by dsimp [j,a,w,v];omega
  have h2:j%9/3=w:=by dsimp [j,a,w,v];omega
  have h3:j%3=v:=by dsimp [j,a,w,v];omega
  have hscan:scannedWork .search (cfg s h k l A B o)=[w,v]:=by
    simp [scannedWork,cfg,tapes,List.range_succ,w,v]
  unfold actualRule code
  rw [hscan]
  have he:rowIndex .search (cfg s h k l A B o).state (inputSymbol F (cfg s h k l A B o).inputHead) [w,v]=j:=by
    simp [j,a,cfg,rowIndex,search_scans,scanCode];omega
  rw [he]
  simp [List.getD_eq_getElem?_getD,List.getElem?_range hj,hd,h1,h2,h3,w,v,a]

theorem step_live (P : Spec) (F : Bits) (s h k l : Nat) (A B : List Nat) (o : Bits)
    (hs:s<P.q) (hv:A.getD k 0<3) (hw:B.getD l 0<3) :
    step .search (some (code P)) F (cfg s h k l A B o)=
      let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
      cfg r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
        (A.set k r.write) (B.set l r.write2) (o++appendAction .search r.out) := by
  have hsl:(cfg s h k l A B o).state<(code P).q:=hs
  rw [step,if_pos hsl,actual_row P F s h k l A B o hs hv hw]
  simp [row,applyRow,cfg,tapes,List.range_succ]

/-- Exact inverse decoder of every legal original search table,
retaining all source actions including genuinely appended output. -/
def decodeAction (C : Code) (s a w v : Nat) : Action :=
  let r:=C.rows.getD (s*36+9*a+3*w+v) (defaultRow C.q)
  ⟨r.dest,r.actions.getD 2 1,r.actions.getD 0 0,r.actions.getD 3 1,
    r.actions.getD 1 0,r.actions.getD 4 1,r.actions.getD 5 0⟩

def decode (C : Code) (hc:Legal .search C) : Spec where
  q:=C.q
  action:=decodeAction C
  pos:=hc.1
  legal:=by
    intro s a w v hs ha hw hv
    let r:=C.rows.getD (s*36+9*a+3*w+v) (defaultRow C.q)
    have hm:r∈C.rows:=getD_mem (by rw [hc.2.1,search_scans];omega)
    obtain ⟨hd,hl,hacts⟩:=(rowOK_iff _ _ _).mp (hc.2.2 _ hm)
    refine ⟨hd,valid_getD hacts _ _ (by decide),valid_getD hacts _ _ (by decide),
      valid_getD hacts _ _ (by decide),valid_getD hacts _ _ (by decide),valid_getD hacts _ _ (by decide),
      valid_getD hacts _ _ (by decide)⟩

theorem row_decode_exact (C : Code) (hc:Legal .search C) (s a w v:Nat)
    (hs:s<C.q) (ha:a<4) (hw:w<3) (hv:v<3) :
    row (decode C hc) s a w v=C.rows.getD (s*36+9*a+3*w+v) (defaultRow C.q) := by
  let r:=C.rows.getD (s*36+9*a+3*w+v) (defaultRow C.q)
  have hm:r∈C.rows:=getD_mem (by rw [hc.2.1,search_scans];omega)
  have hl: r.actions.length=6:=(rowOK_iff _ _ _).mp (hc.2.2 _ hm) |>.2.1
  change ⟨r.dest,[r.actions.getD 0 0,r.actions.getD 1 0,r.actions.getD 2 1,
    r.actions.getD 3 1,r.actions.getD 4 1,r.actions.getD 5 0]⟩=r
  rcases r with ⟨dest,acts⟩
  cases acts with
  | nil=>simp at hl
  | cons b0 acts=>cases acts with
    | nil=>simp at hl
    | cons b1 acts=>cases acts with
      | nil=>simp at hl
      | cons b2 acts=>cases acts with
        | nil=>simp at hl
        | cons b3 acts=>cases acts with
          | nil=>simp at hl
          | cons b4 acts=>cases acts with
            | nil=>simp at hl
            | cons b5 acts=>cases acts with
              | nil=>rfl
              | cons b6 acts=>simp at hl

theorem code_decode (C : Code) (hc:Legal .search C) :
    code (decode C hc)=C := by
  have hl:C.rows.length=C.q*36:=by simpa [search_scans] using hc.2.1
  have hrows:(code (decode C hc)).rows=C.rows:=by
    apply List.ext_getElem?
    intro i
    by_cases hi:i<C.q*36
    · have hj:i<C.rows.length:=by omega
      change ((List.range (C.q*36)).map (fun j=>row (decode C hc) (j/36) (j%36/9) (j%9/3) (j%3)))[i]?=_
      simp only [List.getElem?_map,List.getElem?_range hi,Option.map_some]
      rw [row_decode_exact C hc _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
      have he:i/36*36+9*(i%36/9)+3*(i%9/3)+i%3=i:=by omega
      rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
      rfl
    · have hj:C.rows.length ≤ i := by omega
      change ((List.range (C.q*36)).map (fun j=>row (decode C hc) (j/36) (j%36/9) (j%9/3) (j%3)))[i]?=_
      simp [List.getElem?_range,hi,List.getElem?_eq_none hj]
  exact congrArg (fun rs=>Code.mk C.q rs) hrows

#print axioms row_legal
#print axioms code_legal
#print axioms initial_cfg
#print axioms actual_row
#print axioms step_live
#print axioms row_decode_exact
#print axioms code_decode
end ATG.PaperII.SourceSearchTwin
