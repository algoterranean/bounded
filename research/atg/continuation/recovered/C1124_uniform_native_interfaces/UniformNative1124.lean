import PaperI
namespace UniformNative1124
open PaperI.Native

-- One algorithm, with the machine word (including its header) an input.
def rows (k : Kind) (E F : Bits) (T : Nat) : List Config :=
  makeChain (step k (traceMachine k E) F) (initial k (traceMachine k E) T) T

def wire (k : Kind) (E F : Bits) (T : Nat) : List WireRow :=
 (rows k E F T).map (encodeWire k (codeQ (traceMachine k E)) F.length T)

def packed (k : Kind) (E F : Bits) (T : Nat) : Bits :=
 packTrace k (codeQ (traceMachine k E)) F.length T
 (rankRows (codeQ (traceMachine k E))) (wire k E F T)

theorem rows_checked (k : Kind) (E F : Bits) (T : Nat) :
 checkRows k (traceMachine k E) F T (rows k E F T) = true := by
  apply (checkRows_exact _ _ _ _ _).mpr
  exact ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩

theorem chain_frozen (f : Config → Config) (c : Config) (h : f c = c) (t : Nat) :
 makeChain f c t = List.replicate (t+1) c := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [makeChain,h,ih,List.replicate_succ]

theorem invalid_rows (k : Kind) (E F : Bits) (T : Nat) (hp : parseMarked k E = none) :
 rows k E F T = List.replicate (T+1) (initial k (traceMachine k E) T) :=
 chain_frozen _ _ (invalid_machine_initial_freeze hp) _

theorem invalid_rows_member (k : Kind) (E F : Bits) (T : Nat)
 (hp : parseMarked k E = none) (c : Config) (hc : c ∈ rows k E F T) :
 c = initial k (traceMachine k E) T := by
  rw [invalid_rows _ _ _ _ hp] at hc
  exact (List.mem_replicate.mp hc).2

theorem invalid_row_inv (k : Kind) (E F : Bits) (T : Nat)
 (hp : parseMarked k E = none) (c : Config) (hc : c ∈ rows k E F T) :
 Inv k (traceMachine k E) F T 0 c := by
  rw [invalid_rows_member _ _ _ _ hp _ hc]
  exact initial_inv _ _ _ _

theorem invalid_wire_checked (k : Kind) (E F : Bits) (T : Nat) (hp : parseMarked k E = none) :
 checkWireTrace k E (mark F) T (rankRows (codeQ (traceMachine k E))) (wire k E F T) = true := by
  apply (wireTrace_exact (unmark_mark F)).mpr
  refine ⟨rankRows_ok _, rows k E F T, ?_, (checkRows_exact _ _ _ _ _).mp (rows_checked _ _ _ _)⟩
  unfold wire
  apply decodeList_map
  intro c hc
  apply decodeWire_encode (invalid_row_inv _ _ _ _ hp _ hc) (Nat.zero_le T)
  intro _
  rw [invalid_rows_member _ _ _ _ hp _ hc]
  rfl

theorem invalid_packable (k : Kind) (E F : Bits) (T : Nat) (hp : parseMarked k E = none) :
 (packedCodec k (codeQ (traceMachine k E)) F.length T).good
 (rankRows (codeQ (traceMachine k E)),wire k E F T) := by
  change (listCodec (bitsCodec (width (codeQ (traceMachine k E)))) (codeQ (traceMachine k E)+2)).good _ ∧
    (listCodec (wireCodec k (codeQ (traceMachine k E)) F.length T) (T+1)).good _
  refine ⟨rankRows_packable _, ?_⟩
  rw [listCodec_good]
  constructor
  · simp [wire,rows,makeChain_length]
  · intro w hw
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    exact encodeWire_packable (invalid_row_inv _ _ _ _ hp _ hc) (Nat.zero_le T)

theorem packed_checked (k : Kind) (E F : Bits) (T : Nat) :
 checkPackedTrace k E (mark F) T (packed k E F T) = true := by
  cases hp : parseMarked k E with
  | none =>
    apply (checkPacked_exact (unmark_mark F)).mpr
    exact ⟨_,_,invalid_packable _ _ _ _ hp,rfl,invalid_wire_checked _ _ _ _ hp⟩
  | some C =>
    have hm := traceMachine_valid hp
    have hz := rows_checked k E F T
    rw [hm] at hz
    unfold packed wire
    rw [hm]
    exact checked_packed_roundtrip_valid hp hz

theorem row_member_inv (k : Kind) (E F : Bits) (T : Nat) (c : Config)
 (hc : c ∈ rows k E F T) :
 ∃ i ≤ T, Inv k (traceMachine k E) F T i c := by
  cases hp : parseMarked k E with
  | none => exact ⟨0,Nat.zero_le _,invalid_row_inv _ _ _ _ hp _ hc⟩
  | some C =>
    have hm := traceMachine_valid hp
    have hz := rows_checked k E F T
    rw [hm] at hz
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
    have hi' : i < (rows k E F T).length :=
      (List.getElem?_eq_some_iff.mp hi).1
    have hT : i ≤ T := by
      have hh := makeChain_length (step k (traceMachine k E) F) (initial k (traceMachine k E) T) T
      change (rows k E F T).length=T+1 at hh
      omega
    have he : (rows k E F T).getD i (initial k (some C) T) = c := by
      simp [List.getD_eq_getElem?_getD,hi]
    have hInv := checked_trace_inv hp hz i hT
    rw [he] at hInv
    exact ⟨i,hT,hm.symm ▸ hInv⟩

theorem wire_decode (k : Kind) (E F : Bits) (T : Nat) :
 decodeList (decodeWire k (codeQ (traceMachine k E)) F.length T) (wire k E F T)
 = some (rows k E F T) := by
  unfold wire
  apply decodeList_map
  intro c hc
  obtain ⟨i,hi,hInv⟩ := row_member_inv _ _ _ _ _ hc
  apply decodeWire_encode hInv hi
  intro hk
  subst k
  have hrows := (checkRows_exact _ _ _ _ _).mp (rows_checked .decision E F T)
  obtain ⟨tail,ht⟩ := List.head?_eq_some_iff.mp hrows.2.1
  have hchain := hrows.2.2
  rw [ht] at hchain hc
  exact decision_chain_empty hchain rfl c hc

theorem packed_good (k : Kind) (E F : Bits) (T : Nat) :
 (packedCodec k (codeQ (traceMachine k E)) F.length T).good
 (rankRows (codeQ (traceMachine k E)),wire k E F T) := by
  change (listCodec (bitsCodec (width (codeQ (traceMachine k E)))) (codeQ (traceMachine k E)+2)).good _ ∧
    (listCodec (wireCodec k (codeQ (traceMachine k E)) F.length T) (T+1)).good _
  refine ⟨rankRows_packable _, ?_⟩
  rw [listCodec_good]
  constructor
  · simp [wire,rows,makeChain_length]
  · intro w hw
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,hi,hInv⟩ := row_member_inv _ _ _ _ _ hc
    exact encodeWire_packable hInv hi

theorem packed_readback (k : Kind) (E F : Bits) (T : Nat) :
 unpackTrace k (codeQ (traceMachine k E)) F.length T (packed k E F T) =
 some (rankRows (codeQ (traceMachine k E)),wire k E F T) :=
 unpackTrace_exact.mpr ⟨packed_good _ _ _ _,rfl⟩

theorem supplied_rows_unique (k : Kind) (E F : Bits) (T : Nat) (Z : List Config)
 (h : checkRows k (traceMachine k E) F T Z=true) :
 Z=rows k E F T := checkRows_unique h (rows_checked _ _ _ _)

theorem packed_length (k : Kind) (E F : Bits) (T : Nat) :
 (packed k E F T).length ≤ 21*(E.length+(mark F).length+T+4)^2 :=
 checked_packed_length_bound (packed_checked _ _ _ _)

-- Explicit fixed-degree bound in input length, independent of q and table.
def fixedPacked (s : Nat) (E F : Bits) : Bits :=
 packed .search E F ((F.length+2)^s)

theorem fixed_checked (s : Nat) (E F : Bits) :
 checkPackedTrace .search E (mark F) ((F.length+2)^s) (fixedPacked s E F) = true :=
 packed_checked _ _ _ _

theorem fixed_length (s : Nat) (E F : Bits) :
 (fixedPacked s E F).length ≤ 21*(E.length+(mark F).length+(F.length+2)^s+4)^2 :=
 packed_length _ _ _ _

def lastOutput (s : Nat) (E F : Bits) : Bits :=
 ((rows .search E F ((F.length+2)^s)).getD ((F.length+2)^s)
   (initial .search (traceMachine .search E) ((F.length+2)^s))).output

theorem invalid_output (s : Nat) (E F : Bits) (hp : parseMarked .search E=none) :
 lastOutput s E F = [] := by
  unfold lastOutput
  rw [invalid_rows _ _ _ _ hp]
  simp [List.getD_eq_getElem?_getD,initial]

theorem output_length (s : Nat) (E F : Bits) :
 (lastOutput s E F).length ≤ (F.length+2)^s := by
  cases hp : parseMarked .search E with
  | none => simp [invalid_output _ _ _ hp]
  | some C =>
    have hm := traceMachine_valid hp
    have hz := rows_checked .search E F ((F.length+2)^s)
    rw [hm] at hz
    have hi := checked_trace_inv hp hz ((F.length+2)^s) (Nat.le_refl _)
    unfold lastOutput
    rw [hm]
    exact hi.2.2.2.2.2.2

-- Actual terminal state is part of the lower-bound record (not only output).
def lastConfig (s : Nat) (E F : Bits) : Config :=
 (rows .search E F ((F.length+2)^s)).getD ((F.length+2)^s)
   (initial .search (traceMachine .search E) ((F.length+2)^s))

def success (V : Bits → Bits → Bool) (s : Nat) (E F : Bits) : Bool :=
 match parseMarked .search E with
 | none => false
 | some C => decide ((lastConfig s E F).state = C.q) && V F (lastConfig s E F).output

theorem last_output_exact (s : Nat) (E F : Bits) :
 (lastConfig s E F).output = lastOutput s E F := rfl

theorem success_legal (V : Bits → Bits → Bool) (s : Nat) (E F : Bits) (C : Code)
 (hp : parseMarked .search E = some C) :
 success V s E F = true ↔
 (lastConfig s E F).state=C.q ∧ V F (lastOutput s E F)=true := by
  simp [success,hp,last_output_exact,Bool.and_eq_true]

theorem success_invalid (V : Bits → Bits → Bool) (s : Nat) (E F : Bits)
 (hp : parseMarked .search E = none) : success V s E F = false := by
  simp [success,hp]

theorem invalid_final (s : Nat) (E F : Bits) (hp : parseMarked .search E = none) :
 (lastConfig s E F).state=traceQ E+1 ∧ (lastConfig s E F).output=[] := by
  unfold lastConfig
  rw [invalid_rows _ _ _ _ hp]
  simp [List.getD_eq_getElem?_getD,initial,traceMachine,hp]

theorem failure_state_or_output (V : Bits → Bits → Bool) (s : Nat) (E F : Bits)
 (C : Code) (hp : parseMarked .search E = some C) :
 success V s E F = false ↔
 (lastConfig s E F).state ≠ C.q ∨ V F (lastOutput s E F) = false := by
  rw [← Bool.not_eq_true,success_legal _ _ _ _ _ hp]
  by_cases h : (lastConfig s E F).state = C.q <;> simp [h]

-- Stronger standard certificate theorem: covers nonaccepting states even if
-- the output itself happens to satisfy the verifier.
theorem actual_failure_record (V : Bits → Bits → Bool) (s : Nat) (E F a : Bits)
 (ha : V F a = true) (hf : success V s E F = false) :
 ∃ Z, Z = fixedPacked s E F ∧
  checkPackedTrace .search E (mark F) ((F.length+2)^s) Z = true ∧
  V F a = true ∧ success V s E F = false :=
 ⟨fixedPacked s E F,rfl,fixed_checked _ _ _,ha,hf⟩

theorem perfect_search_decides (V : Bits → Bits → Bool) (s : Nat) (E : Bits)
 (h : ∀ F a, V F a=true → success V s E F=true) :
 ∀ F, success V s E F=true ↔ ∃ a, V F a=true := by
  intro F
  constructor
  · intro hF
    cases hp : parseMarked .search E with
    | none => simp [success,hp] at hF
    | some C =>
      exact ⟨lastOutput s E F, ((success_legal _ _ _ _ _ hp).mp hF).2⟩
  · rintro ⟨a,ha⟩
    exact h F a ha

-- Explicit interface for the failure witness: if a supplied valid assignment
-- exists but the exact last output fails verification, return the full trace,
-- not just a boolean or an arbitrary existential.
theorem failure_record (V : Bits → Bits → Bool) (s : Nat) (E F a : Bits)
 (ha : V F a = true) (hf : V F (lastOutput s E F) = false) :
 ∃ Z, Z = fixedPacked s E F ∧
  checkPackedTrace .search E (mark F) ((F.length+2)^s) Z = true ∧
  V F a = true ∧ V F (lastOutput s E F) = false :=
 ⟨fixedPacked s E F,rfl,fixed_checked _ _ _,ha,hf⟩

-- W_s component: crop a physically generated variable-code decision history
-- at the first terminal, not merely at a bound that might be after halting.
def terminalTime (E F : Bits) (T : Nat) : Nat :=
 (rows .decision E F T).findIdx (fun c => decide (codeQ (traceMachine .decision E) ≤ c.state))

theorem rows_length (k : Kind) (E F : Bits) (T : Nat) :
 (rows k E F T).length=T+1 := makeChain_length _ _ _

theorem terminalTime_correct (E F : Bits) (T : Nat) (C : Code)
 (hp : parseMarked .decision E=some C)
 (h : ∃ c∈rows .decision E F T, C.q≤c.state) :
 let τ := terminalTime E F T
 0<τ ∧ τ≤T ∧
 firstTerminalRows .decision C F τ (projectRows τ (rows .decision E F T)) := by
  let Z := rows .decision E F T
  let τ := terminalTime E F T
  have hm := traceMachine_valid hp
  let pred : Config → Bool := fun c=>decide (C.q≤c.state)
  have hτ : τ = Z.findIdx pred := by simp [τ,terminalTime,Z,hm,pred,codeQ]
  have hlen : Z.length=T+1 := rows_length _ _ _ _
  have hlt : τ < Z.length := by
    rw [hτ]
    obtain ⟨c,hc,hs⟩ := h
    exact List.findIdx_lt_length.mpr ⟨c,hc,by simp [pred,hs]⟩
  have hT : τ≤T := by omega
  have hz : checkRows .decision (some C) F T Z=true := by
    simpa [Z,hm] using rows_checked .decision E F T
  have hfinal : C.q≤(Z.getD τ (initial .decision (some C) T)).state := by
    have hh := ((List.findIdx_eq (p:=pred) (xs:=Z) hlt).mp hτ.symm).1
    simpa [pred,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt] using hh
  have hbefore : ∀ i, i<τ → (Z.getD i (initial .decision (some C) T)).state<C.q := by
    intro i hi
    have hi' : i<Z.length := by omega
    have hh := List.not_of_lt_findIdx (p:=pred) (xs:=Z) (i:=i) (by omega : i<Z.findIdx pred)
    simpa [pred,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi'] using hh
  have hpos : 0<τ := by
    by_cases ht0 : τ=0
    · have hhd := makeChain_head (step .decision (traceMachine .decision E) F) (initial .decision (traceMachine .decision E) T) T
      have hz0 : Z.head?=some (initial .decision (some C) T) := by simpa [Z,rows,hm] using hhd
      have hzero : Z.getD 0 (initial .decision (some C) T)=initial .decision (some C) T := by
        rw [List.getD_eq_getElem?_getD,←List.head?_eq_getElem?,hz0]; rfl
      have hq := (parseMarked_exact hp).choose_spec.2.1
      rw [ht0,hzero,legal_initial_live hp] at hfinal
      omega
    · omega
  have hproject := checked_trace_project hp hT hz
  have hget : ∀ i, i≤τ →
    ((projectRows τ Z).getD i (initial .decision (some C) τ)).state =
    (Z.getD i (initial .decision (some C) T)).state := by
    intro i hi
    have hi' : i<Z.length := by omega
    simp [projectRows,List.getD_eq_getElem?_getD,List.getElem?_map,
      show i<τ+1 by omega,List.getElem?_eq_getElem hi',restrictConfig]
  have hb : (Z.getD τ (initial .decision (some C) T)).state ≤ C.q+1 :=
    (checked_trace_inv hp hz τ hT).1
  refine ⟨hpos,hT,(checkRows_exact _ _ _ _ _).mp hproject,hpos,?_,?_⟩
  · intro i hi
    rw [hget i (by omega)]
    exact hbefore i hi
  · rw [hget τ (Nat.le_refl _)]
    omega

theorem cropped_rows_equal (k : Kind) (E F : Bits) (T t : Nat) (C : Code)
 (hp : parseMarked k E=some C) (ht : t≤T) :
 projectRows t (rows k E F T) = rows k E F t := by
  have hm := traceMachine_valid hp
  have hz := rows_checked k E F T
  rw [hm] at hz
  have hc := checked_trace_project hp ht hz
  apply supplied_rows_unique
  simpa [hm] using hc

-- Explicit capped clock at the *observed* elapsed time. No materialization
-- of b^d is used in the construction, even for variable d.
def clock (b τ d : Nat) : Bits :=
 packClock τ d (((List.range (d+1)).map (PaperI.capped b τ)).map (oneHot (τ+1)))

theorem clock_checked (b τ d : Nat) (hb : 1≤b) (ht : 1≤τ) (h : τ≤b^d) :
 checkPackedClock b τ d (clock b τ d)=true := by
  let vs := (List.range (d+1)).map (PaperI.capped b τ)
  let W := vs.map (oneHot (τ+1))
  have hv : ∀ i, i≤d → vs.getD i 0=PaperI.capped b τ i := by
    intro i hi
    simp [vs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega : i<d+1)]
  have hg : (clockCodec τ d).good W := by
    unfold clockCodec
    rw [listCodec_good]
    constructor
    · simp [W,vs]
    · intro w hw
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hw
      rw [← he]
      exact oneHot_length _ _
  have hd : decodeList (decodeHot (τ+1)) W=some vs := by
    apply decodeList_map
    intro a ha
    obtain ⟨i,_,he⟩ := List.mem_map.mp ha
    have hh := PaperI.capped_eq b τ i hb ht
    have hm := Nat.min_le_left τ (b^i)
    exact decodeHot_exact.mpr ⟨by omega,rfl⟩
  have hc : PaperI.ClockCert b τ d (fun i=>vs.getD i 0) := by
    constructor
    · change vs.getD 0 0=1
      rw [hv _ (by omega)]
      rfl
    constructor
    · intro i hi
      change vs.getD (i+1) 0=min τ (b*vs.getD i 0)
      rw [hv _ (by omega),hv _ (by omega)]
      rfl
    · change vs.getD d 0=τ
      rw [hv _ (by omega)]
      exact (PaperI.capped_clock_iff b τ d hb ht).mpr h
  have hu : unpackClock τ d (packClock τ d W)=some W := by
    simp [unpackClock,packClock,unmark_mark,((clockCodec τ d).exact_decode _ _).mpr ⟨hg,rfl⟩]
  change checkPackedClock b τ d (packClock τ d W)=true
  simp [checkPackedClock,hu,hd,(checkClockVals_exact _ _ _ _).mpr ⟨by simp [vs],hc⟩]

theorem clock_length (b τ d : Nat) (hb : 1≤b) (ht : 1≤τ) (h : τ≤b^d) :
 (clock b τ d).length=(d+1)*(τ+1)+1 :=
 packedClock_length (clock_checked _ _ _ hb ht h)

theorem terminal_clock_record (E F : Bits) (T d : Nat) (C : Code)
 (hp : parseMarked .decision E=some C)
 (h : ∃ c∈rows .decision E F T, C.q≤c.state)
 (hcap : T≤(F.length+2)^d) :
 let τ := terminalTime E F T
 firstTerminalRows .decision C F τ (projectRows τ (rows .decision E F T)) ∧
 checkPackedTrace .decision E (mark F) τ (packed .decision E F τ)=true ∧
 checkPackedClock (F.length+2) τ d (clock (F.length+2) τ d)=true := by
  have hh := terminalTime_correct E F T C hp h
  exact ⟨hh.2.2,packed_checked _ _ _ _,clock_checked _ _ _ (by omega) hh.1 (Nat.le_trans hh.2.1 hcap)⟩

#print axioms cropped_rows_equal
#print axioms terminal_clock_record
#print axioms clock_checked
#print axioms clock_length
#print axioms terminalTime_correct
#print axioms actual_failure_record
#print axioms perfect_search_decides
#print axioms failure_state_or_output
#print axioms wire_decode
#print axioms packed_readback
#print axioms supplied_rows_unique
#print axioms packed_checked
#print axioms fixed_length
#print axioms invalid_output
#print axioms output_length
#print axioms failure_record
end UniformNative1124
