import PaperI
import PaperIIINative

namespace ATGPaperIIIMarked
open ATGPaperIIINative
open ATGPaperIIITrace
set_option maxRecDepth 2048
set_option maxHeartbeats 250000
attribute [local irreducible] rowTable rawTable rowAt

theorem values_eq (bits : List Bool) : PaperI.Native.beValue bits=digitValue bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [PaperI.Native.beValue,digitValue,PaperI.Native.bitNat,ATGPaperIIITrace.bitNat,ih]

def lowerRow (r : Row) : PaperI.Native.Row :=
  ⟨destNum r.next,[symNum r.wa,symNum r.wb,moveNum r.mi,moveNum r.ma,moveNum r.mb,outNum r.out]⟩

theorem lowerRow_legal (r : Row) : PaperI.Native.rowOK .search q (lowerRow r)=true := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := every_row_legal r
  apply (PaperI.Native.rowOK_iff .search q _).mpr
  refine ⟨by unfold lowerRow; dsimp; omega,rfl,?_⟩
  intro a ha
  simp [lowerRow] at ha
  rcases ha with h|h|h|h|h|h <;> subst a <;> assumption

theorem width_eq : PaperI.Native.width q=14 := by decide
theorem rowWidth_eq : PaperI.Native.rowWidth .search q=26 := by decide

def body : List Bool := rowTable.flatMap rowBits
def marked : List Bool := PaperI.Native.mark rawTable
def code : PaperI.Native.Code := ⟨q,rowTable.map lowerRow⟩

theorem body_length : body.length=q*PaperI.Native.scans .search*PaperI.Native.rowWidth .search q := by
  rw [body,row_bits_total,rowTable_length,PaperI.Native.search_scans,rowWidth_eq]
  ac_rfl

theorem raw_split : rawTable=List.replicate q true++false::body := by
  unfold rawTable body
  exact List.append_assoc (List.replicate q true) [false] (rowTable.flatMap rowBits)

theorem parse_row (r : Row) :
    ⟨ PaperI.Native.beValue ((rowBits r).take (PaperI.Native.width q)),
      (List.range (PaperI.Native.fields .search)).map fun j =>
        PaperI.Native.beValue (((rowBits r).drop (PaperI.Native.width q+2*j)).take 2)⟩ =
      lowerRow r := by
  have H := row_fields_roundtrip r
  rcases H with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  change fieldValue (rowBits r) 0 14=destNum r.next at h0
  rw [width_eq]
  rw [show PaperI.Native.fields .search=6 by rfl]
  change PaperI.Native.Row.mk (PaperI.Native.beValue ((rowBits r).take 14))
    ([PaperI.Native.beValue (((rowBits r).drop 14).take 2),
      PaperI.Native.beValue (((rowBits r).drop 16).take 2),
      PaperI.Native.beValue (((rowBits r).drop 18).take 2),
      PaperI.Native.beValue (((rowBits r).drop 20).take 2),
      PaperI.Native.beValue (((rowBits r).drop 22).take 2),
      PaperI.Native.beValue (((rowBits r).drop 24).take 2)])=lowerRow r
  simp only [values_eq]
  have h0' : digitValue ((rowBits r).take 14)=destNum r.next := by simpa [fieldValue] using h0
  rw [h0']
  simp only [fieldValue] at h1 h2 h3 h4 h5 h6
  rw [h1,h2,h3,h4,h5,h6]
  rfl

theorem rowFrom_exact (j : Nat) (h : j<rowTable.length) :
    PaperI.Native.rowFrom .search q body j=lowerRow rowTable[j] := by
  have H := row_slice rowTable j h
  unfold PaperI.Native.rowFrom
  rw [rowWidth_eq,Nat.mul_comm j 26]
  dsimp only
  rw [show (body.drop (26*j)).take 26=rowBits rowTable[j] from H]
  exact parse_row _

theorem rowFrom_generic (q0 : Nat) (hw : PaperI.Native.width q0=14)
    (L : List Row) (j : Nat) (h : j<L.length) :
    PaperI.Native.rowFrom .search q0 (L.flatMap rowBits) j=lowerRow L[j] := by
  have H := row_slice L j h
  have hwidth : PaperI.Native.rowWidth .search q0=26 := by
    unfold PaperI.Native.rowWidth; rw [hw]; rfl
  unfold PaperI.Native.rowFrom
  rw [hwidth,hw,Nat.mul_comm j 26]
  dsimp only
  rw [H]
  rw [← width_eq]
  exact parse_row _

theorem bodyRows_generic (q0 : Nat) (hw : PaperI.Native.width q0=14)
    (L : List Row) (h : L.length=q0*PaperI.Native.scans .search) :
    PaperI.Native.bodyRows .search q0 (L.flatMap rowBits)=L.map lowerRow := by
  apply List.ext_getElem
  · simp only [PaperI.Native.bodyRows,List.length_map,List.length_range,h]
  · intro j h1 h2
    have hj : j<L.length := by simpa only [List.length_map] using h2
    simp only [PaperI.Native.bodyRows,List.getElem_map,List.getElem_range]
    exact rowFrom_generic q0 hw L j hj

theorem rowtable_len : rowTable.length=q*PaperI.Native.scans .search := by
  rw [rowTable_length,PaperI.Native.search_scans,Nat.mul_comm]

theorem bodyRows_exact : PaperI.Native.bodyRows .search q body=code.rows :=
  bodyRows_generic q width_eq rowTable rowtable_len

theorem parse_generic (q0 : Nat) (hq : 0<q0) (hw : PaperI.Native.width q0=14)
    (L : List Row) (h : L.length=q0*PaperI.Native.scans .search)
    (hl : ∀ r∈L, PaperI.Native.rowOK .search q0 (lowerRow r)=true) :
    PaperI.Native.parseRaw .search (List.replicate q0 true++false::(L.flatMap rowBits))=
      some ⟨q0,L.map lowerRow⟩ := by
  have hwidth : PaperI.Native.rowWidth .search q0=26 := by
    unfold PaperI.Native.rowWidth; rw [hw]; rfl
  apply PaperI.Native.parseRaw_exact.mpr
  refine ⟨L.flatMap rowBits,rfl,hq,?_,(bodyRows_generic q0 hw L h).symm,?_⟩
  · change (L.flatMap rowBits).length=q0*PaperI.Native.scans .search*PaperI.Native.rowWidth .search q0
    rw [row_bits_total,h,hwidth,Nat.mul_comm]
  · intro r hr
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hr
    rw [← he]
    exact hl x hx

theorem parse_raw : PaperI.Native.parseRaw .search rawTable=some code := by
  rw [raw_split]
  exact parse_generic q (by decide) width_eq rowTable rowtable_len (fun r _ => lowerRow_legal r)

theorem parse_mark_generic (raw : List Bool) (C : PaperI.Native.Code)
    (h : PaperI.Native.parseRaw .search raw=some C) :
    PaperI.Native.parseMarked .search (PaperI.Native.mark raw)=some C := by
  unfold PaperI.Native.parseMarked
  rw [PaperI.Native.unmark_mark]
  exact h

theorem parse_marked : PaperI.Native.parseMarked .search marked=some code :=
  parse_mark_generic rawTable code parse_raw

theorem code_rule (c : Control) (i : Input) (a b : Sym) :
    code.rows.getD (rowNum c i a b) (PaperI.Native.defaultRow q)=
      lowerRow (table c i a b) := by
  have H := rowTable_lookup c i a b
  simp only [code,List.getD_eq_getElem?_getD,List.getElem?_map,H,Option.map_some,Option.getD_some]

def tape (T : Nat) (f : Nat→Sym) : List Nat :=
  (List.range (T+1)).map (fun i => symNum (f i))

theorem tape_read (T : Nat) (f : Nat→Sym) (i : Nat) (h : i≤T) :
    (tape T f).getD i 0=symNum (f i) := by
  simp [tape,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (show i<T+1 by omega)]

theorem tape_write (T : Nat) (f : Nat→Sym) (i : Nat) (b : Sym) :
    tape T (writeSym f i b)=(tape T f).set i (symNum b) := by
  apply List.ext_getElem
  · simp [tape]
  · intro j h1 h2
    rw [List.getElem_set]
    simp only [tape,List.getElem_map,List.getElem_range,writeSym]
    by_cases h : i=j
    · subst i; simp
    · simp [h,Ne.symm h]

def stateNum (s : Configuration) : Nat :=
  match s.status with | none=>ctrlNum s.physical.control | some true=>q | some false=>q+1

def lowerConfig (T : Nat) (s : Configuration) : PaperI.Native.Config :=
  ⟨stateNum s,s.physical.ih,[s.physical.ah,s.physical.bh],
    [tape T s.physical.a,tape T s.physical.b],s.output⟩

theorem inputNum_read (F : List Bool) (h : Nat) :
    inputNum (readInput F h)=PaperI.Native.inputSymbol F h := by
  unfold readInput PaperI.Native.inputSymbol
  split <;> try rfl
  split <;> try rfl
  cases F.getD (h-1) false <;> rfl

theorem head_move (m : Move) (h : Nat) :
    move m h=PaperI.Native.moveHead h (moveNum m) := by
  cases m <;> simp [move,moveNum,PaperI.Native.moveHead]

theorem output_move (a : Output) (out : List Bool) :
    outputAppend out a=out++PaperI.Native.appendAction .search (outNum a) := by
  cases a <;> simp [outputAppend,outNum,PaperI.Native.appendAction]

theorem scanned_work (s : Configuration) (T : Nat)
    (ha : s.physical.ah≤T) (hb : s.physical.bh≤T) :
    PaperI.Native.scannedWork .search (lowerConfig T s)=
      [symNum (s.physical.a s.physical.ah),symNum (s.physical.b s.physical.bh)] := by
  change [(tape T s.physical.a).getD s.physical.ah 0,
    (tape T s.physical.b).getD s.physical.bh 0]=_
  rw [tape_read _ _ _ ha,tape_read _ _ _ hb]

theorem row_index (c : Control) (i : Input) (a b : Sym) :
    PaperI.Native.rowIndex .search (ctrlNum c) (inputNum i) [symNum a,symNum b]=rowNum c i a b := by
  unfold PaperI.Native.rowIndex PaperI.Native.scanCode rowNum
  rw [PaperI.Native.search_scans]
  simp
  omega

theorem actual_rule (T : Nat) (s : Configuration) (F : List Bool)
    (hs : s.status=none) (ha : s.physical.ah≤T) (hb : s.physical.bh≤T) :
    PaperI.Native.actualRule .search code F (lowerConfig T s)=
      lowerRow (table s.physical.control (readInput F s.physical.ih)
        (s.physical.a s.physical.ah) (s.physical.b s.physical.bh)) := by
  unfold PaperI.Native.actualRule
  rw [scanned_work _ _ ha hb,← inputNum_read]
  have ht : (lowerConfig T s).state=ctrlNum s.physical.control := by simp [lowerConfig,stateNum,hs]
  rw [ht]
  change code.rows.getD (PaperI.Native.rowIndex .search _ _ _) (PaperI.Native.defaultRow q)=_
  rw [row_index,code_rule]
  rfl

theorem lower_update (F : List Bool) (s : Configuration) (T : Nat) (r : Row) :
    lowerConfig T (update F s r)=PaperI.Native.applyRow .search F (lowerConfig T s) (lowerRow r) := by
  have hs : stateNum (update F s r)=destNum r.next := by
    unfold stateNum update
    cases r.next <;> rfl
  change PaperI.Native.Config.mk (stateNum (update F s r)) _ _ _ _ = _
  rw [hs]
  simp only [lowerConfig,update,applyLive,PaperI.Native.applyRow,lowerRow]
  change PaperI.Native.Config.mk (destNum r.next)
    (min (move r.mi s.physical.ih) (F.length+1))
    [move r.ma s.physical.ah,move r.mb s.physical.bh]
    [tape T (writeSym s.physical.a s.physical.ah r.wa),tape T (writeSym s.physical.b s.physical.bh r.wb)]
    (outputAppend s.output r.out) =
    PaperI.Native.Config.mk (destNum r.next)
      (PaperI.Native.moveInput F.length s.physical.ih (moveNum r.mi))
      [PaperI.Native.moveHead s.physical.ah (moveNum r.ma),PaperI.Native.moveHead s.physical.bh (moveNum r.mb)]
      [(tape T s.physical.a).set s.physical.ah (symNum r.wa),
       (tape T s.physical.b).set s.physical.bh (symNum r.wb)]
      (s.output ++ PaperI.Native.appendAction .search (outNum r.out))
  rw [head_move,head_move,head_move,tape_write,tape_write,output_move]
  unfold PaperI.Native.moveInput
  rw [Nat.min_comm]

theorem lower_step (F : List Bool) (T : Nat) (s : Configuration)
    (ha : s.physical.ah≤T) (hb : s.physical.bh≤T) :
    lowerConfig T (nativeStep F s)=PaperI.Native.step .search (some code) F (lowerConfig T s) := by
  cases hs : s.status with
  | none =>
    have h : (lowerConfig T s).state<code.q := by
      change stateNum s<q; simpa [stateNum,hs] using ctrlNum_bound s.physical.control
    simp only [PaperI.Native.step,h,if_pos]
    rw [actual_rule _ _ _ hs ha hb]
    simp only [nativeStep,hs,rowAt_num]
    exact lower_update _ _ _ _
  | some b =>
    have h : code.q≤(lowerConfig T s).state := by
      change q≤stateNum s
      cases b <;> simp [stateNum,hs]
    rw [PaperI.Native.terminal_frozen h, terminal_freeze F s b hs]

theorem lower_initial (T : Nat) :
    lowerConfig T initial=PaperI.Native.initial .search (some code) T := by
  have h := PaperI.Native.legal_initial_live (T:=T) parse_marked
  have hh := PaperI.Native.origin_initial .search (some code) T
  cases he : PaperI.Native.initial .search (some code) T with
  | mk st ih wh wc out =>
    rw [he] at h hh
    obtain ⟨h1,h2,h3,h4⟩ := hh
    dsimp only at h h1 h2 h3 h4
    subst st; subst ih; subst wh; subst wc; subst out
    change PaperI.Native.Config.mk 0 0 [0,0]
      [tape T (fun _=>Sym.blank),tape T (fun _=>Sym.blank)] [] =
      PaperI.Native.Config.mk 0 0 [0,0]
      [List.replicate (T+1) 0,List.replicate (T+1) 0] []
    simp [tape,symNum,List.map_const']

theorem move_le (m : Move) (n : Nat) : move m n≤n+1 := by
  cases m <;> simp [move] <;> omega

theorem native_head_step (F : List Bool) (s : Configuration) :
    (nativeStep F s).physical.ah≤s.physical.ah+1 ∧
      (nativeStep F s).physical.bh≤s.physical.bh+1 := by
  cases hs : s.status with
  | none =>
    simp only [nativeStep,hs,rowAt_num,update,applyLive]
    exact ⟨move_le _ _,move_le _ _⟩
  | some b => simp [terminal_freeze F s b hs]

theorem native_heads (F : List Bool) (n : Nat) :
    (nativeSteps F initial n).physical.ah≤n ∧
      (nativeSteps F initial n).physical.bh≤n := by
  induction n with
  | zero => exact ⟨Nat.zero_le 0,Nat.zero_le 0⟩
  | succ n ih =>
    rw [nativeSteps_last]
    have h := native_head_step F (nativeSteps F initial n)
    omega

def iter (f : PaperI.Native.Config→PaperI.Native.Config) (c : PaperI.Native.Config) : Nat→PaperI.Native.Config
  | 0=>c
  | n+1=>iter f (f c) n

theorem iter_last (f : PaperI.Native.Config→PaperI.Native.Config) (c : PaperI.Native.Config) (n : Nat) :
    iter f c (n+1)=f (iter f c n) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [iter]; exact ih (f c)

theorem iter_makeChain (f : PaperI.Native.Config→PaperI.Native.Config) (c : PaperI.Native.Config)
    (n T : Nat) (h : n≤T) :
    (PaperI.Native.makeChain f c T).getD n c=iter f c n := by
  induction T generalizing c n with
  | zero =>
    have hh : n=0 := by omega
    subst n; rfl
  | succ T ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have hn : n≤T := by omega
      have hl : n<(PaperI.Native.makeChain f (f c) T).length := by rw [PaperI.Native.makeChain_length]; omega
      change ((c::PaperI.Native.makeChain f (f c) T).getD (n+1) c)=_
      rw [List.getD_cons_succ]
      have H := ih (f c) n hn
      rwa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl] at H ⊢

theorem native_iter_link (F : List Bool) (T n : Nat) (h : n≤T) :
    lowerConfig T (nativeSteps F initial n)=
      iter (PaperI.Native.step .search (some code) F) (PaperI.Native.initial .search (some code) T) n := by
  induction n with
  | zero => exact lower_initial T
  | succ n ih =>
    rw [nativeSteps_last,iter_last]
    have hh := native_heads F n
    rw [lower_step _ _ _ (by omega) (by omega),ih (by omega)]

theorem checked_rows_link (F : List Bool) (T n : Nat) (h : n≤T)
    (cs : List PaperI.Native.Config) (hc : PaperI.Native.checkRows .search (some code) F T cs=true) :
    cs.getD n (PaperI.Native.initial .search (some code) T)=lowerConfig T (nativeSteps F initial n) := by
  let f := PaperI.Native.step .search (some code) F
  let c := PaperI.Native.initial .search (some code) T
  have hc' : PaperI.Native.checkRows .search (some code) F T (PaperI.Native.makeChain f c T)=true :=
    (PaperI.Native.checkRows_exact _ _ _ _ _).mpr
      ⟨PaperI.Native.makeChain_length _ _ _,PaperI.Native.makeChain_head _ _ _,PaperI.Native.makeChain_valid _ _ _⟩
  have HE := PaperI.Native.checkRows_unique hc hc'
  rw [HE,iter_makeChain _ _ _ _ h,← native_iter_link F T n h]

theorem supplied_packed_link (F : List Bool) (T : Nat) (w : List Bool)
    (h : PaperI.Native.checkPackedTrace .search marked (PaperI.Native.mark F) T w=true) :
    ∃ R Z cs,
      w=PaperI.Native.packTrace .search q F.length T R Z ∧
      PaperI.Native.RankOK q (PaperI.Native.width q) R ∧
      PaperI.Native.decodeList (PaperI.Native.decodeWire .search q F.length T) Z=some cs ∧
      ∀ n≤T, cs.getD n (PaperI.Native.initial .search (some code) T)=
        lowerConfig T (nativeSteps F initial n) := by
  have hm := PaperI.Native.traceMachine_valid parse_marked
  obtain ⟨R,Z,hg,he,hcheck⟩ := (PaperI.Native.checkPacked_exact (PaperI.Native.unmark_mark F)).mp h
  rw [hm] at he
  obtain ⟨hr,cs,hd,hcs⟩ := (PaperI.Native.wireTrace_exact (PaperI.Native.unmark_mark F)).mp hcheck
  rw [hm] at hr hd hcs
  have hc := (PaperI.Native.checkRows_exact _ _ _ _ _).mpr hcs
  exact ⟨R,Z,cs,he,hr,hd,fun n hn=>checked_rows_link F T n hn cs hc⟩

def rowSource (r : PaperI.Native.Config) (j : Nat) : Bool :=
  if h : r.state<q then
    let c := ctrlDecode ⟨r.state,h⟩
    (symDecode ((r.workCells.getD (if c.swapped then 1 else 0) []).getD j 0)).bit
  else false

def rowSourceHead (r : PaperI.Native.Config) : Nat :=
  if h : r.state<q then
    let c := ctrlDecode ⟨r.state,h⟩
    r.workHeads.getD (if c.swapped then 1 else 0) 0
  else 0

def rowDestHead (r : PaperI.Native.Config) : Nat :=
  if h : r.state<q then
    let c := ctrlDecode ⟨r.state,h⟩
    r.workHeads.getD (if c.swapped then 0 else 1) 0
  else 0

theorem rowSource_exact (s : Configuration) (T j : Nat)
    (hs : s.status=none) (hj : j≤T) :
    rowSource (lowerConfig T s) j=(project s.physical).source j := by
  unfold rowSource
  have he : (lowerConfig T s).state=ctrlNum s.physical.control := by simp [lowerConfig,stateNum,hs]
  rw [dif_pos (he.symm ▸ ctrlNum_bound s.physical.control)]
  have hc : ctrlDecode ⟨(lowerConfig T s).state,he.symm ▸ ctrlNum_bound s.physical.control⟩=s.physical.control := by
    exact (congrArg ctrlDecode (Fin.ext he)).trans (ctrlDecode_num _)
  rw [hc]
  cases h : s.physical.control.swapped
  · change (symDecode (([tape T s.physical.a,tape T s.physical.b].getD (if s.physical.control.swapped then 1 else 0) []).getD j 0)).bit=_
    rw [h]; change (symDecode ((tape T s.physical.a).getD j 0)).bit=_
    rw [tape_read _ _ _ hj,symDecode_num]
    simp [ATGPaperIIINative.project,h]
  · change (symDecode (([tape T s.physical.a,tape T s.physical.b].getD (if s.physical.control.swapped then 1 else 0) []).getD j 0)).bit=_
    rw [h]; change (symDecode ((tape T s.physical.b).getD j 0)).bit=_
    rw [tape_read _ _ _ hj,symDecode_num]
    simp [ATGPaperIIINative.project,h]

theorem rowHeads_exact (s : Configuration) (T : Nat) (hs : s.status=none) :
    rowSourceHead (lowerConfig T s)=(project s.physical).sh ∧
    rowDestHead (lowerConfig T s)=(project s.physical).dh := by
  have he : (lowerConfig T s).state=ctrlNum s.physical.control := by simp [lowerConfig,stateNum,hs]
  have hlt := he.symm ▸ ctrlNum_bound s.physical.control
  have hc : ctrlDecode ⟨(lowerConfig T s).state,hlt⟩=s.physical.control := by
    exact (congrArg ctrlDecode (Fin.ext he)).trans (ctrlDecode_num _)
  unfold rowSourceHead rowDestHead
  rw [dif_pos hlt,dif_pos hlt,hc]
  cases h : s.physical.control.swapped <;> simp [ATGPaperIIINative.project,h,lowerConfig]

/-- Literal packed-trace checkpoint: projection reads only the supplied decoded
    row and chosen source tape, not an independently calculated gate answer. -/
theorem packed_macro_checkpoint (cs : List Command) (tail : List Bool) (T : Nat)
    (ht : 1+96*cs.length≤T) (w : List Bool)
    (h : PaperI.Native.checkPackedTrace .search marked
      (PaperI.Native.mark (rawStream cs++tail)) T w=true) :
    ∃ R Z rows,
      w=PaperI.Native.packTrace .search q (rawStream cs++tail).length T R Z ∧
      PaperI.Native.decodeList (PaperI.Native.decodeWire .search q (rawStream cs++tail).length T) Z=some rows ∧
      let r := rows.getD (1+96*cs.length) (PaperI.Native.initial .search (some code) T)
      let m := execute (project blankPhysical) cs
      (∀ j≤T, rowSource r j=m.source j) ∧
      rowSourceHead r=m.sh ∧ rowDestHead r=m.dh ∧ r.output=[] ∧
      r.inputHead=1+96*cs.length := by
  obtain ⟨R,Z,rows,he,hr,hd,hl⟩ := supplied_packed_link _ _ _ h
  refine ⟨R,Z,rows,he,hd,?_⟩
  dsimp
  rw [hl _ ht]
  have H := native_stream_checkpoint cs tail
  let t := nativeSteps (rawStream cs++tail) initial (1+96*cs.length)
  have H' : project t.physical=execute (project blankPhysical) cs ∧
    t.status=none ∧ t.output=[] ∧ t.physical.ih=1+96*cs.length := H
  change (∀ j≤T, rowSource (lowerConfig T t) j=_) ∧ _ 
  refine ⟨?_,?_,?_,H'.2.2.1,H'.2.2.2⟩
  · intro j hj
    rw [rowSource_exact _ _ _ H'.2.1 hj,H'.1]
  · rw [(rowHeads_exact _ _ H'.2.1).1,H'.1]
  · rw [(rowHeads_exact _ _ H'.2.1).2,H'.1]

/- Dense layered circuit semantics and actual macro compilation. -/
def rowEval (source : Nat→Bool) (gates : List Gate) : Nat→Bool :=
  fun j => gateVal source (gates.getD j ⟨false,[]⟩)

def layerEval (source : Nat→Bool) : List (List Gate)→Nat→Bool
  | []=>source
  | gs::ls=>layerEval (rowEval source gs) ls

theorem fold_congr (x y : Nat→Bool) (mode acc : Bool) (h : Nat) (bs : List Bool)
    (he : ∀ j, h≤j → j<h+bs.length → x j=y j) :
    readFold x mode acc h bs=readFold y mode acc h bs := by
  induction bs generalizing h acc with
  | nil => rfl
  | cons b bs ih =>
    have hh := he h (Nat.le_refl _) (by simp)
    unfold readFold
    rw [hh]
    apply ih
    intro j hj hj'
    exact he j (by omega) (by simp; omega)

theorem gate_congr (x y : Nat→Bool) (g : Gate) (w : Nat)
    (hs : g.select.length=w) (he : ∀ j<w,x j=y j) :
    gateVal x g=gateVal y g := by
  unfold gateVal
  apply fold_congr
  intro j _ hj
  apply he
  simpa [hs] using hj

theorem layer_correct (s : WorkState) (v : Nat→Bool) (ls : List (List Gate)) (g : Nat)
    (hsh : s.sh=0) (hdh : s.dh=0) (hv : ∀ j<g,s.source j=v j)
    (H : ∀ gs∈ls, gs.length=g ∧ ∀ k∈gs, k.select.length=g) :
    let t := execute s (ls.flatMap (fun gs=>layerStream gs g))
    t.sh=0 ∧ t.dh=0 ∧ ∀ j<g,t.source j=layerEval v ls j := by
  induction ls generalizing s v with
  | nil => exact ⟨hsh,hdh,hv⟩
  | cons gs ls ih =>
    have hg := H gs List.mem_cons_self
    let t := execute s (layerStream gs g)
    have ht := layer_macro_correct s gs g hsh hdh hg.1
    have ht' : ∀ j<g,t.source j=rowEval v gs j := by
      intro j hj
      have hh : j<gs.length := by rw [hg.1]; exact hj
      have hmem : gs.getD j ⟨false,[]⟩∈gs :=
        PaperI.Native.getD_mem hh
      rw [ht.2.2 j hj,rowEval]
      exact gate_congr _ _ _ g (hg.2 _ hmem) hv
    have H' : ∀ gs∈ls, gs.length=g ∧ ∀ k∈gs, k.select.length=g :=
      fun L hL=>H L (List.mem_cons_of_mem gs hL)
    have E := ih t (rowEval v gs) ht.1 ht.2.1 ht' H'
    simpa only [List.flatMap_cons,execute_append,layerEval,t] using E

theorem circuit_correct (s : WorkState) (bits : List Bool) (ls : List (List Gate))
    (hsh : s.sh=0) (hdh : s.dh=0)
    (H : ∀ gs∈ls, gs.length=bits.length ∧ ∀ k∈gs,k.select.length=bits.length) :
    let t := execute s (circuitStream bits ls)
    t.sh=0 ∧ t.dh=0 ∧ ∀ j<bits.length,t.source j=layerEval (fun i=>bits.getD i false) ls j := by
  have Hinit := initial_macro_correct s bits hsh
  have E := layer_correct (execute s (initialStream bits))
    (fun i=>bits.getD i false) ls bits.length Hinit.1 (Hinit.2.1.trans hdh) Hinit.2.2 H
  simpa only [circuitStream,execute_append] using E

/-- From one genuine supplied packed trace of the physical interpreter,
    extract the actual evaluated source row of a dense layered circuit. -/
theorem packed_circuit_value (bits : List Bool) (ls : List (List Gate)) (tail : List Bool) (T : Nat)
    (H : ∀ gs∈ls, gs.length=bits.length ∧ ∀ k∈gs,k.select.length=bits.length)
    (ht : 1+96*(circuitStream bits ls).length≤T) (w : List Bool)
    (hw : PaperI.Native.checkPackedTrace .search marked
      (PaperI.Native.mark (rawStream (circuitStream bits ls)++tail)) T w=true) :
    ∃ R Z rows,
      w=PaperI.Native.packTrace .search q (rawStream (circuitStream bits ls)++tail).length T R Z ∧
      PaperI.Native.decodeList (PaperI.Native.decodeWire .search q (rawStream (circuitStream bits ls)++tail).length T) Z=some rows ∧
      let r := rows.getD (1+96*(circuitStream bits ls).length) (PaperI.Native.initial .search (some code) T)
      rowSourceHead r=0 ∧ rowDestHead r=0 ∧
      ∀ j<bits.length,rowSource r j=layerEval (fun i=>bits.getD i false) ls j := by
  obtain ⟨R,Z,rows,he,hd,hr⟩ := packed_macro_checkpoint (circuitStream bits ls) tail T ht w hw
  refine ⟨R,Z,rows,he,hd,?_⟩
  have E := circuit_correct (project blankPhysical) bits ls rfl rfl H
  refine ⟨hr.2.1.trans E.1,hr.2.2.1.trans E.2.1,?_⟩
  intro j hj
  have hj' : j≤T := by rw [circuitStream_length bits ls H] at ht; omega
  exact (hr.1 j hj').trans (E.2.2 j hj)

theorem circuit_prefix_split (bits : List Bool) (ls : List (List Gate)) (z : Nat) :
    circuitStream bits ls=
      circuitStream bits (ls.take z)++(ls.drop z).flatMap (fun gs=>layerStream gs bits.length) := by
  unfold circuitStream
  rw [List.append_assoc,← List.flatMap_append,List.take_append_drop]

theorem take_layers_valid (bits : List Bool) (ls : List (List Gate)) (z : Nat)
    (H : ∀ gs∈ls, gs.length=bits.length ∧ ∀ k∈gs,k.select.length=bits.length) :
    ∀ gs∈ls.take z,gs.length=bits.length ∧ ∀ k∈gs,k.select.length=bits.length := by
  intro gs hg
  exact H gs (List.mem_of_mem_take hg)

theorem layer_checkpoint_time (bits : List Bool) (ls : List (List Gate)) (z : Nat)
    (hz : z≤ls.length) (H : ∀ gs∈ls, gs.length=bits.length ∧ ∀ k∈gs,k.select.length=bits.length) :
    1+96*(circuitStream bits (ls.take z)).length =
      1+96*(2*bits.length+z*(2*bits.length^2+3*bits.length+1)) := by
  rw [circuitStream_length _ _ (take_layers_valid bits ls z H),List.length_take,Nat.min_eq_left hz]

/-- Every represented layer checkpoint of the very same supplied packed
    interpreter history, not a separately supplied shorter computation. -/
theorem packed_layer_value (bits : List Bool) (ls : List (List Gate)) (tail : List Bool)
    (z T : Nat) (hz : z≤ls.length)
    (H : ∀ gs∈ls, gs.length=bits.length ∧ ∀ k∈gs,k.select.length=bits.length)
    (ht : 1+96*(2*bits.length+z*(2*bits.length^2+3*bits.length+1))≤T) (w : List Bool)
    (hw : PaperI.Native.checkPackedTrace .search marked
      (PaperI.Native.mark (rawStream (circuitStream bits ls)++tail)) T w=true) :
    ∃ R Z rows,
      w=PaperI.Native.packTrace .search q (rawStream (circuitStream bits ls)++tail).length T R Z ∧
      PaperI.Native.decodeList (PaperI.Native.decodeWire .search q (rawStream (circuitStream bits ls)++tail).length T) Z=some rows ∧
      let r := rows.getD (1+96*(2*bits.length+z*(2*bits.length^2+3*bits.length+1))) (PaperI.Native.initial .search (some code) T)
      rowSourceHead r=0 ∧ rowDestHead r=0 ∧
      ∀ j<bits.length,rowSource r j=layerEval (fun i=>bits.getD i false) (ls.take z) j := by
  let L := (ls.drop z).flatMap (fun gs=>layerStream gs bits.length)
  have he : rawStream (circuitStream bits ls)++tail =
    rawStream (circuitStream bits (ls.take z))++(rawStream L++tail) := by
    rw [circuit_prefix_split bits ls z]
    simp only [rawStream,List.flatMap_append,List.append_assoc,L]
  have ht' : 1+96*(circuitStream bits (ls.take z)).length≤T := by
    rw [layer_checkpoint_time bits ls z hz H]; exact ht
  rw [he] at hw
  obtain ⟨R,Z,rows,hpack,hd,hv⟩ :=
    packed_circuit_value bits (ls.take z) (rawStream L++tail) T (take_layers_valid bits ls z H) ht' w hw
  refine ⟨R,Z,rows,?_,?_,?_⟩
  · rw [he]; exact hpack
  · rw [he]; exact hd
  · rw [← layer_checkpoint_time bits ls z hz H]; exact hv

end ATGPaperIIIMarked
#print axioms ATGPaperIIIMarked.values_eq
#print axioms ATGPaperIIIMarked.lowerRow_legal
#print axioms ATGPaperIIIMarked.width_eq
#print axioms ATGPaperIIIMarked.rowWidth_eq
#print axioms ATGPaperIIIMarked.body_length
#print axioms ATGPaperIIIMarked.raw_split
#print axioms ATGPaperIIIMarked.parse_row
#print axioms ATGPaperIIIMarked.rowFrom_exact
#print axioms ATGPaperIIIMarked.rowFrom_generic
#print axioms ATGPaperIIIMarked.bodyRows_generic
#print axioms ATGPaperIIIMarked.rowtable_len
#print axioms ATGPaperIIIMarked.bodyRows_exact
#print axioms ATGPaperIIIMarked.parse_generic
#print axioms ATGPaperIIIMarked.parse_raw
#print axioms ATGPaperIIIMarked.parse_mark_generic
#print axioms ATGPaperIIIMarked.parse_marked
#print axioms ATGPaperIIIMarked.code_rule
#print axioms ATGPaperIIIMarked.tape_read
#print axioms ATGPaperIIIMarked.tape_write
#print axioms ATGPaperIIIMarked.inputNum_read
#print axioms ATGPaperIIIMarked.head_move
#print axioms ATGPaperIIIMarked.output_move
#print axioms ATGPaperIIIMarked.scanned_work
#print axioms ATGPaperIIIMarked.row_index
#print axioms ATGPaperIIIMarked.actual_rule
#print axioms ATGPaperIIIMarked.lower_update
#print axioms ATGPaperIIIMarked.lower_step
#print axioms ATGPaperIIIMarked.lower_initial
#print axioms ATGPaperIIIMarked.move_le
#print axioms ATGPaperIIIMarked.native_head_step
#print axioms ATGPaperIIIMarked.native_heads
#print axioms ATGPaperIIIMarked.iter_last
#print axioms ATGPaperIIIMarked.iter_makeChain
#print axioms ATGPaperIIIMarked.native_iter_link
#print axioms ATGPaperIIIMarked.checked_rows_link
#print axioms ATGPaperIIIMarked.supplied_packed_link
#print axioms ATGPaperIIIMarked.rowSource_exact
#print axioms ATGPaperIIIMarked.rowHeads_exact
#print axioms ATGPaperIIIMarked.packed_macro_checkpoint
#print axioms ATGPaperIIIMarked.fold_congr
#print axioms ATGPaperIIIMarked.gate_congr
#print axioms ATGPaperIIIMarked.layer_correct
#print axioms ATGPaperIIIMarked.circuit_correct
#print axioms ATGPaperIIIMarked.packed_circuit_value
#print axioms ATGPaperIIIMarked.circuit_prefix_split
#print axioms ATGPaperIIIMarked.take_layers_valid
#print axioms ATGPaperIIIMarked.layer_checkpoint_time
#print axioms ATGPaperIIIMarked.packed_layer_value
