import FullLive
/-! Generic actual native search output erasure. Native output is
append-only and never participates in row selection. All work actions,
input moves, state labels and physical execution time are unchanged. -/
namespace ATG.PaperII.SilentProjection1438
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)
open ATG.PaperII.WidthRegister1341 (widthHeader)
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def clear (c:Config):Config:={c with output:=[]}

def row (r:Row):Row:=⟨r.dest,[r.actions.getD 0 0,r.actions.getD 1 0,r.actions.getD 2 1,r.actions.getD 3 1,r.actions.getD 4 1,0]⟩

def code (A:Code):Code:=⟨A.q,A.rows.map row⟩

theorem legal (A:Code) (ha:Legal .search A):Legal .search (code A):=by
  refine ⟨ha.1,by simp [code,ha.2.1],?_⟩
  intro r hr
  change r∈A.rows.map row at hr
  obtain ⟨r0,hm,he⟩:=List.mem_map.mp hr
  subst r
  obtain ⟨hd,hl,hv⟩:=(rowOK_iff _ _ _).mp (ha.2.2 _ hm)
  refine (rowOK_iff _ _ _).mpr ⟨hd,by rfl,?_⟩
  have h0:=valid_getD hv 0 0 (by decide)
  have h1:=valid_getD hv 1 0 (by decide)
  have h2:=valid_getD hv 2 1 (by decide)
  have h3:=valid_getD hv 3 1 (by decide)
  have h4:=valid_getD hv 4 1 (by decide)
  simp only [List.getD_eq_getElem?_getD] at h0 h1 h2 h3 h4
  simp [row,h0,h1,h2,h3,h4]

theorem parse (A:Code) (ha:Legal .search A):parseMarked .search (markedCode .search (code A))=some (code A):=serialize_exact _ _ (legal A ha)

theorem rule_map (A:Code) (F:Bits) (c:Config) (ha:Legal .search A) (hs:c.state<A.q)
    (hw:∀ a∈scannedWork .search c,a<3):actualRule .search (code A) F (clear c)=row (actualRule .search A F c):=by
  let j:=rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)
  have hj:j<A.rows.length:=by rw [ha.2.1];exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  unfold actualRule
  change (A.rows.map row).getD j _=row (A.rows.getD j _)
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

theorem apply_map (F:Bits) (c:Config) (r:Row):
    applyRow .search F (clear c) (row r)=clear (applyRow .search F c r):=by
  simp [applyRow,clear,row,tapes,List.range_succ,appendAction,List.getD_eq_getElem?_getD]

theorem step_map (A:Code) (F:Bits) (c:Config) (ha:Legal .search A) (hw:∀ a∈scannedWork .search c,a<3):
    step .search (some (code A)) F (clear c)=clear (step .search (some A) F c):=by
  by_cases hs:c.state<A.q
  · simp only [step,show (clear c).state<(code A).q from hs,hs,if_pos]
    rw [rule_map A F c ha hs hw,apply_map]
  · have hs':(code A).q≤(clear c).state:=Nat.le_of_not_gt hs
    rw [terminal_frozen hs',terminal_frozen (Nat.le_of_not_gt hs)]

theorem iter_inv (A:Code) (F:Bits) (c:Config) (T i t:Nat) (ha:Legal .search A) (hi:Inv .search (some A) F T i c):
    Inv .search (some A) F T (i+t) (iterate (step .search (some A) F) c t):=by
  induction t with
  | zero=>simpa [iterate] using hi
  | succ t ih=>rw [iterate,show i+(t+1)=i+t+1 by omega];exact inv_step (serialize_exact _ _ ha) ih

theorem iter_map (A:Code) (F:Bits) (c:Config) (T i t:Nat) (ha:Legal .search A) (hi:Inv .search (some A) F T i c):
    iterate (step .search (some (code A)) F) (clear c) t=clear (iterate (step .search (some A) F) c t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [iterate,ih,iterate,step_map A F _ ha (inv_scanned (iter_inv A F c T i t ha hi))]

theorem initial_eq (A:Code) (T:Nat):initial .search (some (code A)) T=clear (initial .search (some A) T):=by
  simp [initial,clear,code]

theorem true_origin (A:Code) (F:Bits) (T t:Nat) (ha:Legal .search A):
    iterate (step .search (some (code A)) F) (initial .search (some (code A)) T) t=clear (iterate (step .search (some A) F) (initial .search (some A) T) t):=by
  rw [initial_eq,iter_map A F _ T 0 t ha (initial_inv _ _ _ _)]

def prep:Code:=code HeaderWidthMode1430.code

theorem prep_legal:Legal .search prep:=legal _ HeaderWidthMode1430.legal

theorem prep_run (D:Bits) (q T:Nat) (hq:0<q) (hT:q+2≤T):
    iterate (step .search (some prep) (widthHeader q++D)) (initial .search (some prep) T) (HeaderWidthMode1430.elapsed q)=
      clear (shiftConfig 82 (ModeCleanup1422.C (HeaderWidthMode1430.mir q) T 4 (q+2) 0 0 (RowPadNative1333.countCell (width q)) (ModeCleanup1422.aux (ModeCleanLink1422.modeBit q)) (List.replicate (width q) true))) :=by
  unfold prep
  rw [true_origin _ _ _ _ HeaderWidthMode1430.legal,HeaderWidthMode1430.run D q T hq hT]

theorem prep_live (D:Bits) (q T j:Nat) (hq:0<q) (hT:q+2≤T) (hj:j<HeaderWidthMode1430.elapsed q):
    (iterate (step .search (some prep) (widthHeader q++D)) (initial .search (some prep) T) j).state<86:=by
  unfold prep
  rw [true_origin _ _ _ _ HeaderWidthMode1430.legal]
  exact FullLive1430.live D q T j hq hT hj

theorem prep_first (D:Bits) (q T B:Nat) (hq:0<q) (hT:q+2≤T) (hB:HeaderWidthMode1430.elapsed q≤B):
    firstTerminal (step .search (some prep) (widthHeader q++D)) prep.q (initial .search (some prep) T) B=some (HeaderWidthMode1430.elapsed q):=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨hB,?_,fun j hj=>prep_live D q T j hq hT hj⟩
  rw [prep_run D q T hq hT]
  change 86≤82+(ModeCleanup1422.C (HeaderWidthMode1430.mir q) T 4 (q+2) 0 0 _ _ _).state
  rw [ModeCleanup1422.state_of];decide

#print axioms legal
#print axioms step_map
#print axioms true_origin
#print axioms prep_run
#print axioms prep_first
end ATG.PaperII.SilentProjection1438
