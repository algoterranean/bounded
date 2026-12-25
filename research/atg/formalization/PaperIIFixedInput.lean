import PaperIILiteralVerifier
/-! Compile a genuine native machine with a literal virtual read-only input.
This is a state/head product, not an offline evaluation. The running
machine uses all five actual work tapes and ignores its physical query.
The emitted code depends on the source table and literal input only. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.FixedInput
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteList
open ATG.PaperII.GeneratedList ATG.PaperII.DynamicStages
abbrev Bits := PaperI.Native.Bits

def W (x : Bits) := x.length+2
def Q (C : Code) (x : Bits) := C.q*W x
def state (C : Code) (x : Bits) (s h : Nat) : Nat :=
  if s<C.q then s*W x+h else if s=C.q then Q C x else Q C x+1

def embed (C : Code) (x : Bits) (c : Config) : Config :=
  {c with state:=state C x c.state c.inputHead,inputHead:=0}

def actions (r : Row) : List Nat :=
  [r.actions.getD 0 0,r.actions.getD 1 0,r.actions.getD 2 0,r.actions.getD 3 0,
   r.actions.getD 4 0,1,r.actions.getD 6 1,r.actions.getD 7 1,r.actions.getD 8 1,
   r.actions.getD 9 1,r.actions.getD 10 1]

def sourceRow (C : Code) (x : Bits) (s h off : Nat) : Row :=
  C.rows.getD (s*972+inputSymbol x h*243+off) (defaultRow C.q)

def translate (C : Code) (x : Bits) (h : Nat) (r : Row) : Row :=
  ⟨state C x r.dest (moveInput x.length h (r.actions.getD 5 1)),actions r⟩

def row (C : Code) (x : Bits) (p off : Nat) : Row :=
  translate C x (p%W x) (sourceRow C x (p/W x) (p%W x) off)

def code (C : Code) (x : Bits) : Code :=
  ⟨Q C x,(List.range (Q C x*972)).map (fun j=>row C x (j/972) (j%243))⟩

theorem W_pos (x : Bits) : 0<W x := by simp [W]

theorem live_state (C : Code) (x : Bits) (s h : Nat) (hs:s<C.q) (hh:h<W x) :
    state C x s h<Q C x := by
  rw [state,if_pos hs]
  have hm:=Nat.mul_le_mul_right (W x) (show s+1≤C.q by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm
  unfold Q
  omega

theorem state_dest_bound (C : Code) (x : Bits) (s h : Nat) (hh:h<W x) :
    state C x s h≤Q C x+1 := by
  by_cases hs:s<C.q
  · have h:=live_state C x s h hs hh; omega
  · simp [state,hs]; split <;> omega

theorem state_decode (C : Code) (x : Bits) (s h : Nat) (hs:s<C.q) (hh:h<W x) :
    state C x s h / W x=s ∧ state C x s h % W x=h := by
  rw [state,if_pos hs,Nat.mul_comm s (W x),Nat.mul_add_div (W_pos x),
    Nat.div_eq_of_lt hh,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hh]
  exact ⟨rfl,rfl⟩

theorem state_live_iff (C : Code) (x : Bits) (s h : Nat) (hh:h<W x) :
    state C x s h<Q C x ↔ s<C.q := by
  constructor
  · intro h
    by_cases hs:s<C.q
    · exact hs
    · simp [state,hs] at h
      split at h <;> omega
  · exact fun hs=>live_state C x s h hs hh

theorem sourceRow_mem (C : Code) (x : Bits) (s h off : Nat)
    (hc:Legal .decision C) (hs:s<C.q) (ho:off<243) :
    sourceRow C x s h off∈C.rows := by
  have hi:=inputSymbol_bound x h
  have hl:=hc.2.1
  rw [decision_scans] at hl
  unfold sourceRow
  exact getD_mem (by omega : s*972+inputSymbol x h*243+off<C.rows.length)

theorem translate_legal (C : Code) (x : Bits) (h : Nat) (r : Row)
    (hr:rowOK .decision C.q r=true) :
    rowOK .decision (Q C x) (translate C x h r)=true := by
  obtain ⟨hd,hl,ha⟩ := (rowOK_iff _ _ _).mp hr
  have hi:moveInput x.length h (r.actions.getD 5 1)<W x := by
    have hh:=moveInput_bound x.length h (r.actions.getD 5 1)
    unfold W; omega
  refine (rowOK_iff _ _ _).mpr ⟨state_dest_bound C x _ _ hi,rfl,?_⟩
  intro a hm
  simp only [translate,actions,List.mem_cons,List.not_mem_nil,or_false] at hm
  have h0 (j : Nat) : r.actions.getD j 0<3 := valid_getD ha j 0 (by decide)
  have h1 (j : Nat) : r.actions.getD j 1<3 := valid_getD ha j 1 (by decide)
  rcases hm with h|h|h|h|h|h|h|h|h|h|h <;> subst a <;> first | exact h0 _ | exact h1 _ | decide

theorem row_legal (C : Code) (x : Bits) (p off : Nat)
    (hc:Legal .decision C) (hp:p<Q C x) (ho:off<243) :
    rowOK .decision (Q C x) (row C x p off)=true := by
  apply translate_legal
  apply hc.2.2
  apply sourceRow_mem C x _ _ _ hc _ ho
  exact (Nat.div_lt_iff_lt_mul (W_pos x)).mpr hp

theorem code_legal (C : Code) (x : Bits) (hc:Legal .decision C) :
    Legal .decision (code C x) := by
  refine ⟨by have h:=Nat.mul_pos hc.1 (W_pos x); exact h,
    by simp [code,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  exact row_legal C x _ _ hc
    ((Nat.div_lt_iff_lt_mul (by decide : 0<972)).mpr (List.mem_range.mp hj))
    (Nat.mod_lt _ (by decide))

theorem scans_linear (input : Nat) (work : List Nat) :
    scanCode input work=input*3^work.length+scanCode 0 work := by
  induction work generalizing input with
  | nil => simp [scanCode]
  | cons w work ih =>
    have hcons (z : Nat) : scanCode z (w::work)=scanCode (3*z+w) work := rfl
    rw [hcons,hcons,List.length_cons,Nat.mul_zero,Nat.zero_add]
    rw [ih (3*input+w),ih w,Nat.pow_succ]
    simp [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.add_assoc]

theorem work_offset (c : Config) (hw:∀ a∈scannedWork .decision c,a<3) :
    scanCode 0 (scannedWork .decision c)<243 := by
  have h:=scanCode_bound 0 (scannedWork .decision c) hw
  have hl:(scannedWork .decision c).length=5 := by simp [scannedWork,tapes]
  rw [hl] at h
  exact h

theorem source_actual (C : Code) (x : Bits) (c : Config) :
    actualRule .decision C x c=
      sourceRow C x c.state c.inputHead (scanCode 0 (scannedWork .decision c)) := by
  unfold actualRule sourceRow rowIndex
  rw [scans_linear]
  have hl:(scannedWork .decision c).length=5 := by simp [scannedWork,tapes]
  rw [hl]
  simp [decision_scans,Nat.add_assoc]

theorem actual_translate (C : Code) (x F : Bits) (c : Config)
    (hs:c.state<C.q) (hh:c.inputHead<W x)
    (hw:∀ a∈scannedWork .decision c,a<3) :
    actualRule .decision (code C x) F (embed C x c)=
      translate C x c.inputHead (actualRule .decision C x c) := by
  have hl:=live_state C x c.state c.inputHead hs hh
  have hd:=state_decode C x c.state c.inputHead hs hh
  have hoff:=work_offset c hw
  have hwork:scannedWork .decision (embed C x c)=scannedWork .decision c := rfl
  have hidx : rowIndex .decision (embed C x c).state
      (inputSymbol F (embed C x c).inputHead) (scannedWork .decision (embed C x c)) =
      state C x c.state c.inputHead*972+scanCode 0 (scannedWork .decision c) := by
    rw [hwork]
    simp [rowIndex,embed,inputSymbol,decision_scans]
  let j:=state C x c.state c.inputHead*972+scanCode 0 (scannedWork .decision c)
  have hj:j<Q C x*972 := by dsimp [j]; omega
  have hq:j/972=state C x c.state c.inputHead := by dsimp [j]; omega
  have ho:j%243=scanCode 0 (scannedWork .decision c) := by dsimp [j]; omega
  unfold actualRule code
  rw [hidx]
  change ((List.range (Q C x*972)).map (fun j=>row C x (j/972) (j%243))).getD j _=_
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some,hq,ho]
  rw [row,hd.1,hd.2]
  change translate C x c.inputHead (sourceRow C x c.state c.inputHead (scanCode 0 (scannedWork .decision c)))=translate C x c.inputHead (actualRule .decision C x c)
  rw [source_actual]

theorem apply_translate (C : Code) (x F : Bits) (c : Config) (r : Row) :
    applyRow .decision F (embed C x c) (translate C x c.inputHead r)=
      embed C x (applyRow .decision x c r) := by
  cases c
  simp [applyRow,embed,translate,actions,tapes,List.range_succ,appendAction,moveInput,moveHead]

theorem step_sim (C : Code) (x F : Bits) (c : Config)
    (hh:c.inputHead<W x) (hw:∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (code C x)) F (embed C x c)=embed C x (step .decision (some C) x c) := by
  by_cases hs:c.state<C.q
  · have hL: (embed C x c).state<(code C x).q := live_state C x _ _ hs hh
    simp only [step,hs,hL,if_pos,actual_translate C x F c hs hh hw,apply_translate]
  · have hL: ¬(embed C x c).state<(code C x).q := by
      change ¬state C x c.state c.inputHead<Q C x
      rw [state_live_iff C x _ _ hh]
      exact hs
    simp only [step,hs,hL,if_false]

theorem embed_initial (C : Code) (x : Bits) (T : Nat) (hc:Legal .decision C) :
    embed C x (initial .decision (some C) T)=initial .decision (some (code C x)) T := by
  have hn:C.rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro h
    have hl:=hc.2.1
    rw [h] at hl
    simp [decision_scans] at hl
    have := hc.1
    omega
  have hc' := code_legal C x hc
  have hn':(code C x).rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro h
    have hl:=hc'.2.1
    rw [h] at hl
    simp [decision_scans] at hl
    have := hc'.1
    omega
  simp [initial,hn,hn',embed,state,hc.1]

theorem chain_sim (C : Code) (x F : Bits) (T i t : Nat) (c : Config)
    (hc:Legal .decision C) (hi:PaperI.Native.Inv .decision (some C) x T i c) :
    makeChain (step .decision (some (code C x)) F) (embed C x c) t=
      (makeChain (step .decision (some C) x) c t).map (embed C x) := by
  induction t generalizing i c with
  | zero => rfl
  | succ t ih =>
    have hh:c.inputHead<W x:=by have h:=hi.2.1; unfold W; omega
    rw [makeChain,step_sim C x F c hh (inv_scanned hi),makeChain,List.map_cons,
      ih (i+1) _ (inv_step (serialize_exact _ _ hc) hi)]

theorem getD_map (C : Code) (x : Bits) (c : Config) (l : List Config) (j : Nat)
    (hj:j<l.length) :
    (l.map (embed C x)).getD j (embed C x c)=embed C x (l.getD j c) := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

theorem runs_sim (C : Code) (x F : Bits) (T i t : Nat) (c z : Config)
    (hc:Legal .decision C) (hi:PaperI.Native.Inv .decision (some C) x T i c)
    (hr:Runs C x c t z) :
    Runs (code C x) F (embed C x c) t (embed C x z) := by
  have hchain:=chain_sim C x F T i t c hc hi
  have hlen:=makeChain_length (step .decision (some C) x) c t
  constructor
  · unfold endAt tr at *
    rw [hchain,getD_map C x c _ t (by omega)]
    exact congrArg (embed C x) hr.1
  · intro j hj
    unfold tr
    rw [hchain,getD_map C x c _ j (by omega)]
    have hsource:=hr.2 j hj
    have hinv:=trajectory_inv C x c T i j hc hi
    have he: (makeChain (step .decision (some C) x) c t).getD j c=endAt C x c j := by
      unfold endAt tr
      exact makeChain_getD_at _ _ _ _ _ (by omega)
    have hh:((makeChain (step .decision (some C) x) c t).getD j c).inputHead<W x := by
      rw [he]
      have h:=hinv.2.1
      unfold W; omega
    exact live_state C x _ _ hsource hh

theorem origin_runs_sim (C : Code) (x F : Bits) (T t : Nat) (z : Config)
    (hc:Legal .decision C) (hr:Runs C x (initial .decision (some C) T) t z) :
    Runs (code C x) F (initial .decision (some (code C x)) T) t (embed C x z) := by
  rw [←embed_initial C x T hc]
  exact runs_sim C x F T 0 t _ z hc (initial_inv _ _ _ _) hr

theorem terminal_state_yes (C : Code) (x : Bits) (c : Config) (h:c.state=C.q) :
    (embed C x c).state=(code C x).q := by
  simp [embed,state,h,code]

theorem terminal_state_no (C : Code) (x : Bits) (c : Config) (h:c.state=C.q+1) :
    (embed C x c).state=(code C x).q+1 := by
  simp [embed,state,h,code]
  omega

/-- Same physical key layout: all five source work tapes are literally
the five work tapes in the specialized machine, not a simulated snapshot. -/
theorem terminal_key_layout (C : Code) (x key old : Bits) (T h : Nat) :
    embed C x {ATG.PaperII.KeyMove.initialCfg key old T with state:=C.q,inputHead:=h} =
      shiftConfig (code C x).q (ATG.PaperII.KeyMove.initialCfg key old T) := by
  simp [embed,state,code,shiftConfig,ATG.PaperII.KeyMove.initialCfg,ATG.PaperII.KeyMove.cfg]

theorem terminal_fail_layout (C : Code) (x key old : Bits) (T h : Nat) :
    embed C x {ATG.PaperII.KeyMove.initialCfg key old T with state:=C.q+1,inputHead:=h} =
      shiftConfig ((code C x).q+1) (ATG.PaperII.KeyMove.initialCfg key old T) := by
  simp [embed,state,code,shiftConfig,ATG.PaperII.KeyMove.initialCfg,ATG.PaperII.KeyMove.cfg]
  omega

/-- A source generator may leave its own read-only input head anywhere at
terminal; after specialization that virtual head disappears into control.
Actual output and work-head readiness are preserved on every actual query. -/
theorem generator_specializes (G : Code) (x F key old : Bits) (T t h : Nat)
    (hg:Legal .decision G) (ht:0<t) (hT:ATG.PaperII.KeyMove.K key old≤T)
    (hr:Runs G x (initial .decision (some G) T) t
      {ATG.PaperII.KeyMove.initialCfg key old T with state:=G.q,inputHead:=h}) :
    ready (code G x) F T ⟨key,old,t⟩ := by
  refine ⟨ht,hT,?_⟩
  have hrun:=origin_runs_sim G x F T t _ hg hr
  rw [terminal_key_layout] at hrun
  exact hrun

def checkReport (C : Code) (x : Bits) (r : CheckReport) : CheckReport :=
  ⟨r.ticks,embed C x r.last,r.key,r.old⟩

/-- Specialize any actual native certificate checker at literal data x.
Its verdict comes from the genuine source chronology; no Boolean reply is
computed in the compiler. Exact failed physical layout survives. -/
theorem checker_specializes (C : Code) (x F : Bits) (T : Nat) (r : CheckReport)
    (hc:Legal .decision C) (hr:checkReady C x T r) :
    checkReady (code C x) F T (checkReport C x r) ∧
      (checkOK (code C x) (checkReport C x r) ↔ checkOK C r) := by
  refine ⟨⟨hr.1,origin_runs_sim C x F T r.ticks r.last hc hr.2.1,?_⟩,?_⟩
  · rcases hr.2.2 with h|⟨hn,hT,hl⟩
    · exact Or.inl (terminal_state_yes C x r.last h)
    · refine Or.inr ⟨terminal_state_no C x r.last hn,hT,?_⟩
      unfold checkReport
      rw [hl]
      exact terminal_fail_layout C x r.key r.old T 0
  · rcases hr.2.2 with h|⟨hn,hT,hl⟩
    · simp [checkOK,checkReport,h,terminal_state_yes C x r.last h]
    · simp [checkOK,checkReport,hn,terminal_state_no C x r.last hn]

theorem code_word_size (C : Code) (x : Bits) (hc:Legal .decision C) :
    (markedCode .decision (code C x)).length≤Q C x+2+972*Q C x*(Q C x+24) := by
  rw [serialize_length _ _ (code_legal C x hc),decision_scans,rowWidth]
  change Q C x+2+Q C x*972*(width (Q C x)+22)≤_
  have hw:width (Q C x)≤Q C x+2 := by
    have := Nat.log2_le_self (Q C x+1)
    unfold width; omega
  rw [Nat.mul_comm (Q C x) 972]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem parse_exact (C : Code) (x : Bits) (hc:Legal .decision C) :
    parseMarked .decision (markedCode .decision (code C x))=some (code C x) :=
  serialize_exact _ _ (code_legal C x hc)

#print axioms chain_sim
#print axioms getD_map
#print axioms runs_sim
#print axioms origin_runs_sim
#print axioms terminal_state_yes
#print axioms terminal_state_no
#print axioms terminal_key_layout
#print axioms terminal_fail_layout
#print axioms generator_specializes
#print axioms checker_specializes
#print axioms code_word_size
#print axioms parse_exact

#print axioms W_pos
#print axioms live_state
#print axioms state_dest_bound
#print axioms state_decode
#print axioms state_live_iff
#print axioms sourceRow_mem
#print axioms translate_legal
#print axioms row_legal
#print axioms code_legal
#print axioms scans_linear
#print axioms work_offset
#print axioms source_actual
#print axioms actual_translate
#print axioms apply_translate
#print axioms step_sim
#print axioms embed_initial
end ATG.PaperII.FixedInput
