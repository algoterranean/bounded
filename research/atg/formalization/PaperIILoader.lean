import PaperI

/-! Literal native decision-table compilation. This establishes exact
construction and parse/row correspondence for actual legal finite tables;
then specializes to the literal loading component of the LCC compiler. -/
namespace ATG.PaperII.Loader
open PaperI.Native

def blocks {α : Type} (enc : α→Bits) (xs : List α) : Bits :=
  (xs.map enc).flatten

theorem blocks_length {α : Type} (enc : α→Bits) (xs : List α) (B : Nat)
    (h : ∀ x∈xs,(enc x).length=B) :
    (blocks enc xs).length=xs.length*B := by
  induction xs with
  | nil => simp [blocks]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [blocks,List.map_cons,List.flatten_cons,List.length_append,List.length_cons] at *
    rw [ha,ht,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem blocks_chunk {α : Type} (enc : α→Bits) (xs : List α) (B i : Nat)
    (h : ∀ x∈xs,(enc x).length=B) (hi : i<xs.length) (dummy : α) :
    ((blocks enc xs).drop (i*B)).take B = enc (xs.getD i dummy) := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons a xs =>
      have ha := h a (by simp)
      simp [blocks,Nat.zero_mul,←ha]
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons a xs =>
      have ha := h a (by simp)
      have ht := ih xs (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simp at hi; omega)
      have hd : (blocks enc (a::xs)).drop B = blocks enc xs := by
        rw [←ha]
        simp [blocks]
      rw [Nat.succ_mul,Nat.add_comm,←List.drop_drop,hd]
      simpa using ht

def rowBits (_k : Kind) (q : Nat) (r : Row) : Bits :=
  beBits (width q) r.dest ++ blocks (beBits 2) r.actions

theorem rowBits_length (k : Kind) (q : Nat) (r : Row)
    (h : rowOK k q r=true) :
    (rowBits k q r).length=rowWidth k q := by
  have hh := (rowOK_iff k q r).mp h
  rw [rowBits,List.length_append,beBits_length,blocks_length _ _ 2
    (fun x _ => beBits_length 2 x),hh.2.1]
  simp [rowWidth,Nat.mul_comm]

def bodyBits (k : Kind) (q : Nat) (rs : List Row) : Bits :=
  blocks (rowBits k q) rs

def markedCode (k : Kind) (C : Code) : Bits :=
  mark (List.replicate C.q true ++ false::bodyBits k C.q C.rows)

def Legal (k : Kind) (C : Code) : Prop :=
  C.q>0 ∧ C.rows.length=C.q*scans k ∧ ∀ r∈C.rows,rowOK k C.q r=true

theorem bodyBits_length (k : Kind) (C : Code) (h : Legal k C) :
    (bodyBits k C.q C.rows).length=C.q*scans k*rowWidth k C.q := by
  rw [bodyBits,blocks_length _ _ _ (fun r hr => rowBits_length k C.q r (h.2.2 r hr)),h.2.1]

theorem rowDecode (k : Kind) (q : Nat) (r : Row) (h : rowOK k q r=true) :
    {dest := beValue ((rowBits k q r).take (width q)),
     actions := (List.range (fields k)).map fun j =>
       beValue (((rowBits k q r).drop (width q+2*j)).take 2)} = r := by
  obtain ⟨hd,ha,hacts⟩ := (rowOK_iff k q r).mp h
  have hdest : ((rowBits k q r).take (width q)) = beBits (width q) r.dest := by
    unfold rowBits
    calc
      _ = (beBits (width q) r.dest ++ blocks (beBits 2) r.actions).take
          (beBits (width q) r.dest).length := by rw [beBits_length]
      _ = _ := List.take_left
  have hdrop : (rowBits k q r).drop (width q) = blocks (beBits 2) r.actions := by
    unfold rowBits
    calc
      _ = (beBits (width q) r.dest ++ blocks (beBits 2) r.actions).drop
          (beBits (width q) r.dest).length := by rw [beBits_length]
      _ = _ := List.drop_left
  have hdestv := beBits_value (width q) r.dest (Nat.lt_of_le_of_lt hd (width_bound q))
  have hact : (List.range (fields k)).map (fun j =>
       beValue (((rowBits k q r).drop (width q+2*j)).take 2)) = r.actions := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i<fields k
    · have hi' : i<r.actions.length := by omega
      simp [hi,List.getElem?_eq_getElem hi']
      rw [←List.drop_drop,hdrop,Nat.mul_comm,
        blocks_chunk _ _ _ _ (fun x _ => beBits_length 2 x) hi' 0]
      have hmem : r.actions.getD i 0∈r.actions := getD_mem hi'
      rw [beBits_value _ _ (by have := hacts _ hmem; omega)]
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
    · simp [hi,List.getElem?_eq_none (by omega : r.actions.length≤i)]
  rw [hdest,hdestv,hact]

theorem rowFrom_body (k : Kind) (C : Code) (h : Legal k C)
    (i : Nat) (hi : i<C.rows.length) :
    rowFrom k C.q (bodyBits k C.q C.rows) i = C.rows.getD i (defaultRow C.q) := by
  have hm := getD_mem (d:=defaultRow C.q) hi
  unfold rowFrom bodyBits
  dsimp only
  rw [blocks_chunk _ _ _ _ (fun r hr => rowBits_length k C.q r (h.2.2 r hr)) hi _]
  exact rowDecode _ _ _ (h.2.2 _ hm)

theorem bodyRows_roundtrip (k : Kind) (C : Code) (h : Legal k C) :
    bodyRows k C.q (bodyBits k C.q C.rows)=C.rows := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<C.rows.length
  · have hj : i<C.q*scans k := by rw [←h.2.1]; exact hi
    simp [bodyRows,hj,List.getElem?_eq_getElem hi,
      rowFrom_body k C h i hi,List.getD_eq_getElem?_getD]
  · have hj : ¬i<C.q*scans k := by rw [←h.2.1]; exact hi
    simp [bodyRows,hj,List.getElem?_eq_none (by omega : C.rows.length≤i)]

theorem serialize_exact (k : Kind) (C : Code) (h : Legal k C) :
    parseMarked k (markedCode k C)=some C := by
  unfold parseMarked markedCode
  simp only [unmark_mark,Option.bind_some]
  apply parseRaw_exact.mpr
  exact ⟨bodyBits k C.q C.rows,rfl,h.1,bodyBits_length k C h,
    (bodyRows_roundtrip k C h).symm,h.2.2⟩

theorem serialize_length (k : Kind) (C : Code) (h : Legal k C) :
    (markedCode k C).length=C.q+2+C.q*scans k*rowWidth k C.q :=
  parseMarked_length (serialize_exact k C h)

#print axioms blocks_length
#print axioms blocks_chunk
#print axioms rowBits_length
#print axioms bodyBits_length
#print axioms rowDecode
#print axioms rowFrom_body
#print axioms bodyRows_roundtrip
#print axioms serialize_exact
#print axioms serialize_length
end ATG.PaperII.Loader

namespace ATG.PaperII.Loader
open PaperI.Native

/-- The actual writes use the physical ternary alphabet: blank=0,
bit 0=1, bit 1=2. Input stays at its sentinel; auxiliary heads at origin. -/
def trit (b : Bool) : Nat := bitNat b+1
def loadRow (w : Bits) (i : Nat) : Row :=
  ⟨i+1,[trit (w.getD i false),0,0,0,0,1,2,1,1,1,1]⟩
def shiftRow (n : Nat) (r : Row) : Row := ⟨n+r.dest,r.actions⟩
def loader (w : Bits) (C : Code) : Code :=
  ⟨w.length+C.q,
    (List.range (w.length*scans .decision)).map (fun j => loadRow w (j/scans .decision))
    ++ C.rows.map (shiftRow w.length)⟩

theorem trit_lt (b : Bool) : trit b<3 := by cases b <;> decide

theorem loadRow_legal (w : Bits) (i q : Nat) (hi : i<q) :
    rowOK .decision q (loadRow w i)=true := by
  apply (rowOK_iff _ _ _).mpr
  refine ⟨by simp [loadRow]; omega,rfl,?_⟩
  intro a ha
  simp only [loadRow,List.mem_cons,List.not_mem_nil,or_false] at ha
  have ht := trit_lt (w.getD i false)
  omega

theorem shiftRow_legal (q n : Nat) (r : Row) (h : rowOK .decision q r=true) :
    rowOK .decision (n+q) (shiftRow n r)=true := by
  rcases (rowOK_iff _ _ _).mp h with ⟨hd,hl,ha⟩
  exact (rowOK_iff _ _ _).mpr ⟨by simp [shiftRow]; omega,hl,ha⟩

theorem loader_legal (w : Bits) (C : Code) (h : Legal .decision C) :
    Legal .decision (loader w C) := by
  constructor
  · have hq := h.1
    simp [loader]; omega
  constructor
  · simp [loader,h.2.1,Nat.add_mul]
  · intro r hr
    simp only [loader,List.mem_append,List.mem_map,List.mem_range] at hr
    rcases hr with ⟨j,hj,rfl⟩ | ⟨r,hr,rfl⟩
    · apply loadRow_legal
      have hs : 0<scans .decision := by decide
      have hd : j/scans .decision < w.length :=
        (Nat.div_lt_iff_lt_mul hs).mpr hj
      change j/scans .decision < w.length+C.q
      omega
    · exact shiftRow_legal _ _ _ (h.2.2 _ hr)

theorem loader_parse (w : Bits) (C : Code) (h : Legal .decision C) :
    parseMarked .decision (markedCode .decision (loader w C))=some (loader w C) :=
  serialize_exact _ _ (loader_legal w C h)

theorem loader_row_actual (w : Bits) (C : Code) (F : Bits) (c : Config)
    (hs : c.state<w.length) (hw : ∀ a∈scannedWork .decision c,a<3) :
    actualRule .decision (loader w C) F c = loadRow w c.state := by
  let j := rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hj : j<w.length*scans .decision := rowIndex_bound _ _ _ _ _ hs
      (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hb : scanCode (inputSymbol F c.inputHead) (scannedWork .decision c) < scans .decision := by
    have h := scanCode_bound (inputSymbol F c.inputHead) (scannedWork .decision c) hw
    have hl : (scannedWork .decision c).length=tapes .decision := by simp [scannedWork]
    rw [hl] at h
    have hh := Nat.mul_le_mul_right (3^(tapes .decision))
      (show inputSymbol F c.inputHead+1≤4 by have := inputSymbol_bound F c.inputHead; omega)
    exact Nat.lt_of_lt_of_le h hh
  have hd : j/scans .decision=c.state := by
    dsimp [j,rowIndex]
    rw [Nat.mul_comm c.state (scans .decision),
      Nat.mul_add_div (by decide : scans .decision>0),Nat.div_eq_of_lt hb,Nat.add_zero]
  unfold actualRule loader
  change (((List.range (w.length*scans .decision)).map (fun j => loadRow w (j/scans .decision)) ++
    C.rows.map (shiftRow w.length)).getD j _) = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hj)]
  simp [hj,hd]

/-- Every continuation row is also actually shifted in the emitted table,
including both terminal destinations. -/
theorem loader_shifted_row (w : Bits) (C : Code) (i : Nat) (hi : i<C.rows.length) :
    (loader w C).rows.getD (w.length*scans .decision+i) (defaultRow (loader w C).q) =
      shiftRow w.length (C.rows.getD i (defaultRow C.q)) := by
  unfold loader
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp),List.length_map,List.length_range,
    Nat.add_sub_cancel_left]
  simp [List.getElem?_eq_getElem hi]

/-- A concrete physical work-tape row after writing i literal bits.
T is only the supplied trace horizon/space; the loader code does not use it. -/
def tapeLoaded (w : Bits) (T i : Nat) : List Nat :=
  (w.take i).map trit ++ List.replicate (T+1-i) 0

def loadingConfig (w : Bits) (T i : Nat) : Config :=
  ⟨i,0,i::List.replicate 4 0,
    tapeLoaded w T i :: List.replicate 4 (List.replicate (T+1) 0),[]⟩

theorem tapeLoaded_length (w : Bits) (T i : Nat) (hi : i≤w.length) (hT : i≤T+1) :
    (tapeLoaded w T i).length=T+1 := by
  simp [tapeLoaded,List.length_take,Nat.min_eq_left hi]
  omega

theorem tapeLoaded_next (w : Bits) (T i : Nat) (hi : i<w.length) (hT : i≤T) :
    (tapeLoaded w T i).set i (trit (w.getD i false)) = tapeLoaded w T (i+1) := by
  unfold tapeLoaded
  have hl : ((w.take i).map trit).length=i := by simp [List.length_take,Nat.min_eq_left (by omega : i≤w.length)]
  rw [List.set_append_right i (trit (w.getD i false)) (by omega),hl,Nat.sub_self]
  rw [List.take_succ_eq_append_getElem hi,List.map_append]
  have htail : T+1-i=(T-i)+1 := by omega
  rw [htail,List.replicate_succ]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.append_assoc,
    show T+1-(i+1)=T-i by omega]

theorem initial_loading (w : Bits) (C : Code) (T : Nat) (h : Legal .decision C) :
    initial .decision (some (loader w C)) T=loadingConfig w T 0 := by
  have hl := (loader_legal w C h).2.1
  have hq := (loader_legal w C h).1
  have hnonempty : (loader w C).rows.isEmpty=false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have h0 : (loader w C).rows.length=0 := by simpa using he
    rw [hl,decision_scans] at h0
    omega
  simp [initial,hnonempty,loadingConfig,tapeLoaded,tapes,List.replicate_succ]

/-- One literal update is an actual native step of the compiled full table. -/
theorem loading_next (w : Bits) (C : Code) (T i : Nat) (F : Bits)
    (_h : Legal .decision C) (hi : i<w.length) (hT : i≤T) :
    step .decision (some (loader w C)) F (loadingConfig w T i) =
      loadingConfig w T (i+1) := by
  have hs : (loadingConfig w T i).state < (loader w C).q := by simp [loadingConfig,loader]; omega
  have hw : ∀ a∈scannedWork .decision (loadingConfig w T i),a<3 := by
    intro a ha
    have hh : PaperI.Native.Inv .decision (some (loader w C)) F T i (loadingConfig w T i) := by
      unfold PaperI.Native.Inv
      refine ⟨by simp [loadingConfig,loader,codeQ]; omega,by simp [loadingConfig],
        rfl,?_,rfl,?_,by simp [loadingConfig]⟩
      · intro j hj
        simp [loadingConfig] at hj
        rcases hj with rfl | rfl <;> omega
      · intro xs hx
        simp [loadingConfig] at hx
        rcases hx with rfl | rfl
        · refine ⟨tapeLoaded_length w T i (by omega) (by omega),?_⟩
          intro b hb
          change b ∈ (w.take i).map trit ++ List.replicate (T+1-i) 0 at hb
          rcases List.mem_append.mp hb with hb | hb
          · rcases List.mem_map.mp hb with ⟨k,_,rfl⟩
            exact trit_lt _
          · have hb' : b=0 := (List.mem_replicate.mp hb).2
            omega
        · simp [List.mem_replicate]
    exact inv_scanned hh a ha
  have ha := loader_row_actual w C F (loadingConfig w T i) hi hw
  rw [step]
  simp only [hs,if_pos,ha]
  simp [applyRow,loadingConfig,loadRow,tapes,moveInput,moveHead,appendAction,
    List.range_succ,List.replicate_succ]
  simpa using tapeLoaded_next w T i hi hT

#print axioms trit_lt
#print axioms loadRow_legal
#print axioms shiftRow_legal
#print axioms loader_legal
#print axioms loader_parse
#print axioms loader_row_actual
#print axioms loader_shifted_row
#print axioms tapeLoaded_length
#print axioms tapeLoaded_next
#print axioms initial_loading
#print axioms loading_next
end ATG.PaperII.Loader

namespace ATG.PaperII.Loader
open PaperI.Native

/-- Chronological rows for the literal prefix at a supplied finite horizon;
the proof below identifies them with the actual native trajectory. -/
def loadRowsAux (w : Bits) (T i : Nat) : Nat → List Config
  | 0 => [loadingConfig w T i]
  | n+1 => loadingConfig w T i :: loadRowsAux w T (i+1) n

theorem loading_chain (w : Bits) (C : Code) (F : Bits) (T i n : Nat)
    (h : Legal .decision C) (hi : i+n≤w.length) (ht : w.length≤T) :
    makeChain (step .decision (some (loader w C)) F) (loadingConfig w T i) n =
      loadRowsAux w T i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,loading_next w C T i F h (by omega) (by omega),loadRowsAux,
      ih (i+1) (by omega)]

theorem loadRowsAux_getD (w : Bits) (T i n j : Nat) (hj : j≤n) (d : Config) :
    (loadRowsAux w T i n).getD j d = loadingConfig w T (i+j) := by
  induction n generalizing i j with
  | zero =>
    have he : j=0 := by omega
    subst j
    simp [loadRowsAux]
  | succ n ih =>
    cases j with
    | zero => simp [loadRowsAux]
    | succ j =>
      have hh := ih (i+1) j (by omega)
      simpa [loadRowsAux,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem loader_prefix_actual (w : Bits) (C : Code) (F : Bits)
    (h : Legal .decision C) :
    let Z := loadRowsAux w w.length 0 w.length
    checkRows .decision (some (loader w C)) F w.length Z=true ∧
    ∀ j≤w.length, Z.getD j (initial .decision (some (loader w C)) w.length) =
      loadingConfig w w.length j := by
  intro Z
  have hi := initial_loading w C w.length h
  have hc : makeChain (step .decision (some (loader w C)) F)
      (initial .decision (some (loader w C)) w.length) w.length=Z := by
    rw [hi,loading_chain w C F w.length 0 w.length h (by omega) (Nat.le_refl _)]
  constructor
  · rw [←hc]
    exact (checkRows_exact _ _ _ _ _).mpr
      ⟨makeChain_length _ _ _, makeChain_head _ _ _,makeChain_valid _ _ _⟩
  · intro j hj
    exact (by simpa only [Nat.zero_add] using loadRowsAux_getD w w.length 0 w.length j hj (initial .decision (some (loader w C)) w.length))

/-- Exact packed prefix on the actual serialized full table. No continuation
steps are asserted; loading enters shifted continuation state n at time n. -/
theorem compiled_loader_prefix (w : Bits) (C : Code) (F : Bits)
    (h : Legal .decision C) :
    ∃ Z z, checkRows .decision (some (loader w C)) F w.length Z=true ∧
      checkPackedTrace .decision (markedCode .decision (loader w C))
        (mark F) w.length z=true ∧
      (Z.getD w.length (initial .decision (some (loader w C)) w.length)).state=w.length ∧
      (Z.getD w.length (initial .decision (some (loader w C)) w.length)).workHeads=
        w.length::List.replicate 4 0 ∧
      (Z.getD w.length (initial .decision (some (loader w C)) w.length)).workCells=
        (w.map trit ++ [0])::List.replicate 4 (List.replicate (w.length+1) 0) ∧
      (∀ j<w.length,(Z.getD j (initial .decision (some (loader w C)) w.length)).state <
        (loader w C).q) := by
  have hh := loader_prefix_actual w C F h
  have hp := loader_parse w C h
  dsimp only at hh
  have hz := checked_packed_roundtrip_valid hp hh.1
  have ht := hh.2 w.length (Nat.le_refl _)
  refine ⟨_,_,hh.1,hz,?_,?_,?_,?_⟩
  · rw [ht]; rfl
  · rw [ht]; rfl
  · rw [ht]; simp [loadingConfig,tapeLoaded]
  · intro j hj
    rw [hh.2 j (by omega)]
    simp [loadingConfig,loader]
    omega

theorem loader_code_length (w : Bits) (C : Code) (h : Legal .decision C) :
    let q := w.length+C.q
    (markedCode .decision (loader w C)).length =
      q+2+972*q*(width q+22) := by
  intro q
  rw [serialize_length _ _ (loader_legal w C h)]
  simp [loader,rowWidth,decision_scans,fields,q,Nat.mul_comm]

theorem loader_code_polynomial (w : Bits) (C : Code) (h : Legal .decision C) :
    let q := w.length+C.q
    (markedCode .decision (loader w C)).length ≤ q+2+972*q*(q+24) := by
  intro q
  rw [loader_code_length w C h]
  have hw : width q ≤ q+2 := by
    have := Nat.log2_le_self (q+1)
    simp [width]; omega
  dsimp [q] at hw
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  omega

#print axioms loading_chain
#print axioms loadRowsAux_getD
#print axioms loader_prefix_actual
#print axioms compiled_loader_prefix
#print axioms loader_code_length
#print axioms loader_code_polynomial
end ATG.PaperII.Loader

namespace ATG.PaperII.Loader
open PaperI.Native

def shiftConfig (n : Nat) (c : Config) : Config := {c with state:=n+c.state}

theorem shifted_rule (w : Bits) (C : Code) (F : Bits) (c : Config)
    (h : Legal .decision C) (hs : c.state<C.q)
    (hw : ∀ a∈scannedWork .decision c,a<3) :
    actualRule .decision (loader w C) F (shiftConfig w.length c) =
      shiftRow w.length (actualRule .decision C F c) := by
  let j := rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hj : j<C.rows.length := by
    rw [h.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hrow : rowIndex .decision (shiftConfig w.length c).state
        (inputSymbol F (shiftConfig w.length c).inputHead)
        (scannedWork .decision (shiftConfig w.length c)) =
      w.length*scans .decision+j := by
    simp [shiftConfig,scannedWork,rowIndex,j,Nat.add_mul,Nat.add_assoc]
  unfold actualRule
  rw [hrow,loader_shifted_row w C j hj]

/-- Every actual legal continuation transition is preserved by compilation;
both terminal verdicts remain ordinal terminal states. -/
theorem continuation_step (w : Bits) (C : Code) (F : Bits) (c : Config)
    (h : Legal .decision C) (hw : ∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (loader w C)) F (shiftConfig w.length c) =
      shiftConfig w.length (step .decision (some C) F c) := by
  by_cases hs : c.state<C.q
  · have hs' : (shiftConfig w.length c).state<(loader w C).q := by
      simp [shiftConfig,loader,hs]
    simp only [step,hs,hs',if_pos]
    rw [shifted_rule w C F c h hs hw]
    rfl
  · have hs' : (loader w C).q≤(shiftConfig w.length c).state := by
      simp [shiftConfig,loader]; omega
    rw [terminal_frozen hs',terminal_frozen (Nat.le_of_not_gt hs)]

theorem continuation_start (w : Bits) (T : Nat) :
    loadingConfig w T w.length =
      shiftConfig w.length {loadingConfig w T w.length with state:=0} := by
  simp [shiftConfig,loadingConfig]

/-- The continuation after the literal prefix is an actual native machine
trajectory, not an assumed reinterpretation of a relocated code. -/
theorem continuation_chain (w : Bits) (C : Code) (F : Bits) (c : Config) (T i n : Nat)
    (h : Legal .decision C) (hi : PaperI.Native.Inv .decision (some C) F T i c) :
    makeChain (step .decision (some (loader w C)) F) (shiftConfig w.length c) n =
      (makeChain (step .decision (some C) F) c n).map (shiftConfig w.length) := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,makeChain,List.map_cons,continuation_step w C F c h (inv_scanned hi)]
    rw [ih _ (i+1) (inv_step (serialize_exact .decision C h) hi)]

#print axioms shifted_rule
#print axioms continuation_step
#print axioms continuation_start
#print axioms continuation_chain
end ATG.PaperII.Loader

namespace ATG.PaperII.Loader
open PaperI.Native

theorem makeChain_getD_at (f : Config→Config) (c d : Config) (n j : Nat) (hj : j≤n) :
    (makeChain f c n).getD j d = (makeChain f c j).getD j c := by
  induction j generalizing c n with
  | zero => cases n <;> rfl
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      change (makeChain f (f c) n).getD j d =
        (makeChain f (f c) j).getD j c
      rw [ih _ _ (by omega)]
      have ht := ih (f c) j (Nat.le_refl _)
      -- Both expressions are the same actual j-th row, independently of default.
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
      have hlen := makeChain_length f (f c) j
      simp [List.getElem?_eq_getElem (by omega : j<(makeChain f (f c) j).length)]

/-- Concatenation of chronological trajectories, with the duplicated
entry row removed from the prefix. -/
theorem makeChain_splice (f : Config→Config) (c : Config) (n t : Nat) :
    makeChain f c (n+t) = (makeChain f c n).take n ++
      makeChain f ((makeChain f c n).getD n c) t := by
  induction n generalizing c with
  | zero => simp [makeChain]
  | succ n ih =>
    rw [show n+1+t=n+t+1 by omega,makeChain,ih (f c),makeChain]
    simp only [List.take_succ_cons,List.cons_append,List.getD_cons_succ]
    have he := makeChain_getD_at f (f c) c n n (Nat.le_refl _)
    rw [he]

/-- Actual complete native chronology is the n-row literal loader
followed by the real shifted continuation trajectory. -/
theorem compiled_whole_chain (w : Bits) (C : Code) (F : Bits) (t : Nat)
    (h : Legal .decision C)
    (hi : PaperI.Native.Inv .decision (some C) F (w.length+t) w.length
      {loadingConfig w (w.length+t) w.length with state:=0}) :
    let T:=w.length+t
    let c:={loadingConfig w T w.length with state:=0}
    makeChain (step .decision (some (loader w C)) F)
      (initial .decision (some (loader w C)) T) T =
      (loadRowsAux w T 0 w.length).take w.length ++
        (makeChain (step .decision (some C) F) c t).map (shiftConfig w.length) := by
  intro T c
  rw [makeChain_splice,initial_loading w C T h,
    loading_chain w C F T 0 w.length h (by omega) (by dsimp [T]; omega)]
  rw [loadRowsAux_getD w T 0 w.length w.length (Nat.le_refl _) _]
  simp only [Nat.zero_add]
  rw [continuation_start w T]
  exact congrArg ((loadRowsAux w T 0 w.length).take w.length ++ ·)
    (continuation_chain w C F c T w.length t h hi)

#print axioms makeChain_getD_at
#print axioms makeChain_splice
#print axioms compiled_whole_chain
end ATG.PaperII.Loader

namespace ATG.PaperII.Loader
open PaperI.Native

theorem loaded_start_inv (w : Bits) (C : Code) (F : Bits) (T : Nat)
    (hT : w.length≤T) :
    PaperI.Native.Inv .decision (some C) F T w.length
      {loadingConfig w T w.length with state:=0} := by
  unfold PaperI.Native.Inv
  refine ⟨by simp [codeQ],by simp [loadingConfig],rfl,?_,rfl,?_,by simp [loadingConfig]⟩
  · intro j hj
    simp [loadingConfig] at hj
    rcases hj with rfl | rfl <;> omega
  · intro xs hx
    simp [loadingConfig] at hx
    rcases hx with rfl | rfl
    · refine ⟨tapeLoaded_length w T w.length (Nat.le_refl _) (by omega),?_⟩
      intro b hb
      change b ∈ (w.take w.length).map trit ++ List.replicate (T+1-w.length) 0 at hb
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_map.mp hb with ⟨k,_,rfl⟩
        exact trit_lt _
      · have hb' : b=0 := (List.mem_replicate.mp hb).2
        omega
    · simp [List.mem_replicate]

theorem loadRowsAux_length (w : Bits) (T i n : Nat) :
    (loadRowsAux w T i n).length=n+1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [loadRowsAux,ih]

/-- Exact elapsed composition: any supplied real first-terminal
continuation trajectory at the loaded entry row yields the serialized
full machine first-terminal history at n+t, with the actual verdict. -/
theorem compiled_first_terminal (w : Bits) (C : Code) (F : Bits) (t : Nat)
    (h : Legal .decision C)
    (ht : t>0)
    (hLive : let T:=w.length+t
      let c:={loadingConfig w T w.length with state:=0}
      ∀ j<t, ((makeChain (step .decision (some C) F) c t).getD j c).state<C.q)
    (hLast : let T:=w.length+t
      let c:={loadingConfig w T w.length with state:=0}
      let z:=(makeChain (step .decision (some C) F) c t).getD t c
      z.state=C.q ∨ z.state=C.q+1) :
    ∃ Z z,
      firstTerminalRows .decision (loader w C) F (w.length+t) Z ∧
      checkPackedTrace .decision (markedCode .decision (loader w C)) (mark F) (w.length+t) z=true ∧
      (let T:=w.length+t
       let c:={loadingConfig w T w.length with state:=0}
       (Z.getD T (initial .decision (some (loader w C)) T)).state =
        w.length+((makeChain (step .decision (some C) F) c t).getD t c).state) := by
  let T:=w.length+t
  let c:Config:={loadingConfig w T w.length with state:=0}
  let S:=makeChain (step .decision (some C) F) c t
  let init:=initial .decision (some (loader w C)) T
  let Z:=makeChain (step .decision (some (loader w C)) F) init T
  have hz : checkRows .decision (some (loader w C)) F T Z=true :=
    (checkRows_exact _ _ _ _ _).mpr
      ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have hpack := checked_packed_roundtrip_valid (loader_parse w C h) hz
  have hwhole : Z=(loadRowsAux w T 0 w.length).take w.length ++
      S.map (shiftConfig w.length) :=
    compiled_whole_chain w C F t h (loaded_start_inv w C F T (by dsimp [T]; omega))
  have ha : ((loadRowsAux w T 0 w.length).take w.length).length=w.length := by
    simp [List.length_take,loadRowsAux_length]
  have hS : S.length=t+1 := makeChain_length _ _ _
  have hprefix (j : Nat) (hj : j<w.length) : Z.getD j init=loadingConfig w T j := by
    rw [hwhole,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),
      List.getElem?_take]
    simp only [hj,if_pos]
    simpa only [Nat.zero_add,List.getD_eq_getElem?_getD] using
      loadRowsAux_getD w T 0 w.length j (by omega) init
  have hsuffix (j : Nat) (hj : j≤t) :
      Z.getD (w.length+j) init=shiftConfig w.length (S.getD j c) := by
    rw [hwhole,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),ha,
      Nat.add_sub_cancel_left]
    simp [List.getElem?_eq_getElem (by omega : j<S.length)]
  refine ⟨Z,_,⟨(checkRows_exact _ _ _ _ _).mp hz,by omega,?_,?_⟩,hpack,?_⟩
  · intro j hj
    by_cases hpre : j<w.length
    · rw [hprefix j hpre]
      simp [loader,loadingConfig]
      omega
    · have hj' : j-w.length<t := by omega
      have hEq : j=w.length+(j-w.length) := by omega
      rw [hEq,hsuffix (j-w.length) (by omega)]
      have hlive : (S.getD (j-w.length) c).state<C.q := hLive _ hj'
      change w.length+(S.getD (j-w.length) c).state<w.length+C.q
      omega
  · change (Z.getD (w.length+t) init).state=(loader w C).q ∨
      (Z.getD (w.length+t) init).state=(loader w C).q+1
    rw [hsuffix t (Nat.le_refl _)]
    change (S.getD t c).state=C.q ∨ (S.getD t c).state=C.q+1 at hLast
    change w.length+(S.getD t c).state=w.length+C.q ∨
      w.length+(S.getD t c).state=w.length+C.q+1
    rcases hLast with he | he <;> omega
  · change (Z.getD (w.length+t) init).state=w.length+(S.getD t c).state
    rw [hsuffix t (Nat.le_refl _)]
    rfl

#print axioms loaded_start_inv
#print axioms loadRowsAux_length
#print axioms compiled_first_terminal
end ATG.PaperII.Loader

namespace ATG.PaperII.Loader
open PaperI.Native

theorem compiled_clock_terminal (w : Bits) (C : Code) (F : Bits) (t d : Nat)
    (h : Legal .decision C) (ht : t>0) (hd : d>0)
    (hc : w.length+t≤(F.length+2)^d)
    (hLive : let T:=w.length+t
      let c:={loadingConfig w T w.length with state:=0}
      ∀ j<t, ((makeChain (step .decision (some C) F) c t).getD j c).state<C.q)
    (hLast : let T:=w.length+t
      let c:={loadingConfig w T w.length with state:=0}
      let z:=(makeChain (step .decision (some C) F) c t).getD t c
      z.state=C.q ∨ z.state=C.q+1) :
    ∃ Z z cert vals,
      Term (loader w C) F d (w.length+t) Z vals ∧
      checkPackedTrace .decision (markedCode .decision (loader w C)) (mark F) (w.length+t) z=true ∧
      checkPackedClock (F.length+2) (w.length+t) d cert=true := by
  rcases compiled_first_terminal w C F t h ht hLive hLast with ⟨Z,z,hZ,hz,_⟩
  rcases (term_clock_exact (loader w C) F d (w.length+t) Z).mpr ⟨hd,hZ,hc⟩ with ⟨vals,hv⟩
  rcases packedClock_exists (by omega) (by omega) hc with ⟨cert,hcert⟩
  exact ⟨Z,z,cert,vals,hv,hz,hcert⟩

#print axioms compiled_clock_terminal
end ATG.PaperII.Loader
