import PaperIILoader

/-! A real fixed native two-live-state decision continuation for raw key
comparison. A literal key is on work tape zero from origin with a blank
suffix, other tapes blank. Compare actual input bits and sentinels; mismatch
and length differences return actual NO, equality actual YES. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.Comparator
open PaperI.Native ATG.PaperII.Loader

def actions (w mIn mW : Nat) : List Nat :=
  [w,0,0,0,0,mIn,mW,1,1,1,1]

def cmpRow (s input work : Nat) : Row :=
  if s=0 then ⟨1,actions work 2 1⟩
  else if input=3 ∧ work=0 then ⟨2,actions work 1 1⟩
  else if (input=1 ∨ input=2) ∧ input=work then ⟨1,actions work 2 2⟩
  else ⟨3,actions work 1 1⟩

def code : Code :=
  ⟨2,(List.range (2*972)).map (fun j =>
    cmpRow (j/972) ((j%972)/243) ((j%243)/81))⟩

theorem cmpRow_legal (s input work : Nat) (hw : work<3) :
    rowOK .decision 2 (cmpRow s input work)=true := by
  unfold cmpRow
  split
  · apply (rowOK_iff _ _ _).mpr; simp [actions,fields]; omega
  · split
    · apply (rowOK_iff _ _ _).mpr; simp [actions,fields]; omega
    · split
      · apply (rowOK_iff _ _ _).mpr; simp [actions,fields]; omega
      · apply (rowOK_iff _ _ _).mpr; simp [actions,fields]; omega

theorem code_legal : Legal .decision code := by
  refine ⟨by decide,by simp [code,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  apply cmpRow_legal
  exact (Nat.div_lt_iff_lt_mul (by decide : 0<81)).mpr
    (by have := Nat.mod_lt j (by decide : 0<243); omega)

theorem code_parse : parseMarked .decision (markedCode .decision code)=some code :=
  serialize_exact _ _ code_legal

def tape (key : Bits) (T : Nat) : List Nat :=
  key.map trit ++ List.replicate (T+1-key.length) 0

def cfg (key : Bits) (T s i ih : Nat) : Config :=
  ⟨s,ih,i::List.replicate 4 0,tape key T::List.replicate 4 (List.replicate (T+1) 0),[]⟩

def symbol (key : Bits) (i : Nat) : Nat :=
  match key[i]? with | none => 0 | some b => trit b

theorem symbol_lt (key : Bits) (i : Nat) : symbol key i<3 := by
  unfold symbol
  split
  · decide
  · exact trit_lt _

theorem tape_length (key : Bits) (T : Nat) (hT : key.length≤T) :
    (tape key T).length=T+1 := by simp [tape]; omega

theorem tape_getD (key : Bits) (T i : Nat) (_hT : key.length≤T) :
    (tape key T).getD i 0 = symbol key i := by
  unfold tape symbol
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i<key.length
  · rw [List.getElem?_append_left (by simpa using hi)]
    simp [List.getElem?_eq_getElem hi]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi),List.length_map]
    simp [List.getElem?_eq_none (Nat.le_of_not_gt hi),List.getElem?_replicate]
    split <;> simp

theorem tape_preserve (key : Bits) (T i : Nat) (hk : key.length≤T) (hi : i≤T) :
    (tape key T).set i (symbol key i) = tape key T := by
  have hlen := tape_length key T hk
  have hh : i<(tape key T).length := by omega
  have he := tape_getD key T i hk
  rw [←he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
  exact List.set_getElem_self hh

theorem scanned_exact (key : Bits) (T s i ih : Nat) (hk : key.length≤T) :
    scannedWork .decision (cfg key T s i ih)=[symbol key i,0,0,0,0] := by
  simp [scannedWork,cfg,tapes,List.range_succ,List.replicate_succ]
  exact tape_getD key T i hk

theorem actual_rule (key F : Bits) (T s i ih : Nat) (hk : key.length≤T) (hs : s<2) :
    actualRule .decision code F (cfg key T s i ih) =
      cmpRow s (inputSymbol F ih) (symbol key i) := by
  have hu := inputSymbol_bound F ih
  have hv := symbol_lt key i
  have hidx : rowIndex .decision (cfg key T s i ih).state
      (inputSymbol F (cfg key T s i ih).inputHead) (scannedWork .decision (cfg key T s i ih)) =
      s*972 + inputSymbol F ih*243 + symbol key i*81 := by
    rw [scanned_exact key T s i ih hk]
    simp [rowIndex,scanCode,decision_scans,cfg]
    omega
  let j:=s*972+inputSymbol F ih*243+symbol key i*81
  have hj : j<2*972 := by dsimp [j]; omega
  have hq : j/972=s := by dsimp [j]; omega
  have hin : j%972/243=inputSymbol F ih := by dsimp [j]; omega
  have hw : j%243/81=symbol key i := by dsimp [j]; omega
  unfold actualRule code
  rw [hidx]
  change ((List.range (2*972)).map (fun j =>
      cmpRow (j/972) ((j%972)/243) ((j%243)/81))).getD j _ = _
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some,hq,hin,hw]

/-- Apply a legal comparator action, preserving the actual preloaded tape. -/
theorem apply_cmp (key F : Bits) (T s i ih dest mIn mW : Nat)
    (hk : key.length≤T) (hi : i≤T) :
    applyRow .decision F (cfg key T s i ih)
      ⟨dest,actions (symbol key i) mIn mW⟩ =
      cfg key T dest (moveHead i mW) (moveInput F.length ih mIn) := by
  simp [applyRow,cfg,actions,tapes,List.range_succ,List.replicate_succ,appendAction,
    moveHead,tape_preserve key T i hk hi]

theorem start_step (key F : Bits) (T : Nat) (hk : key.length≤T) :
    step .decision (some code) F (cfg key T 0 0 0)=cfg key T 1 0 1 := by
  rw [step]
  change (if 0<2 then applyRow .decision F (cfg key T 0 0 0)
    (actualRule .decision code F (cfg key T 0 0 0)) else cfg key T 0 0 0) = _
  rw [if_pos (by decide),actual_rule key F T 0 0 0 hk (by decide)]
  change applyRow .decision F (cfg key T 0 0 0) ⟨1,actions (symbol key 0) 2 1⟩ = _
  rw [apply_cmp key F T 0 0 0 1 2 1 hk (Nat.zero_le _)]
  simp [moveHead,moveInput]

theorem input_at (F : Bits) (i : Nat) (hi : i≤F.length) :
    inputSymbol F (i+1) = match F[i]? with | none => 3 | some b => trit b := by
  unfold inputSymbol
  by_cases h : i<F.length
  · have h' : i+1≤F.length := by omega
    simp [h',List.getElem?_eq_getElem h,trit]
  · have h' : ¬i+1≤F.length := by omega
    simp [h',List.getElem?_eq_none (by omega : F.length≤i)]

/-- Both next input bits exist and match, hence one real compare transition
advances both heads. -/
theorem match_step (key F : Bits) (T i : Nat) (hk : key.length≤T)
    (hi : i<T) (hf : i<F.length) (b : Bool)
    (hw : key[i]?=some b) (hx : F[i]?=some b) :
    step .decision (some code) F (cfg key T 1 i (i+1)) =
      cfg key T 1 (i+1) (i+2) := by
  rw [step]
  change (if 1<2 then applyRow .decision F (cfg key T 1 i (i+1))
    (actualRule .decision code F (cfg key T 1 i (i+1))) else _) = _
  rw [if_pos (by decide),actual_rule key F T 1 i (i+1) hk (by decide),
    input_at F i (by omega)]
  simp only [hw,hx,symbol]
  have hRow : cmpRow 1 (trit b) (trit b)=⟨1,actions (trit b) 2 2⟩ := by
    cases b <;> decide
  rw [hRow]
  have ha := apply_cmp key F T 1 i (i+1) 1 2 2 hk (by omega)
  simp only [symbol,hw] at ha
  rw [ha]
  simp [moveHead,moveInput]
  rw [Nat.min_eq_right (by omega)]

/-- Both end markers reached: actual YES. -/
theorem equal_end_step (key F : Bits) (T i : Nat) (hk : key.length≤T)
    (hi : i≤T) (hf : i≤F.length) (hw : key[i]?=none) (hx : F[i]?=none) :
    step .decision (some code) F (cfg key T 1 i (i+1)) =
      cfg key T 2 i (i+1) := by
  rw [step]
  change (if 1<2 then applyRow .decision F (cfg key T 1 i (i+1))
    (actualRule .decision code F (cfg key T 1 i (i+1))) else _) = _
  rw [if_pos (by decide),actual_rule key F T 1 i (i+1) hk (by decide),input_at F i hf]
  simp only [hw,hx,symbol]
  change applyRow .decision F (cfg key T 1 i (i+1)) ⟨2,actions 0 1 1⟩ = _
  have ha := apply_cmp key F T 1 i (i+1) 2 1 1 hk hi
  simp only [symbol,hw] at ha
  rw [ha]
  simp [moveHead,moveInput]
  rw [Nat.min_eq_right (by omega)]

/-- Any unequal symbols including end-vs-bit cause actual NO. -/
theorem mismatch_step (key F : Bits) (T i : Nat) (hk : key.length≤T)
    (hi : i≤T) (hf : i≤F.length) (hne : key[i]?≠F[i]?) :
    step .decision (some code) F (cfg key T 1 i (i+1)) =
      cfg key T 3 i (i+1) := by
  rw [step]
  change (if 1<2 then applyRow .decision F (cfg key T 1 i (i+1))
    (actualRule .decision code F (cfg key T 1 i (i+1))) else _) = _
  rw [if_pos (by decide),actual_rule key F T 1 i (i+1) hk (by decide),input_at F i hf]
  have hRow : cmpRow 1 (match F[i]? with | none => 3 | some b => trit b)
      (symbol key i) = ⟨3,actions (symbol key i) 1 1⟩ := by
    unfold symbol
    cases hw : key[i]? <;> cases hx : F[i]? <;> simp_all [cmpRow,trit,bitNat]
    all_goals split <;> simp_all
  rw [hRow,apply_cmp key F T 1 i (i+1) 3 1 1 hk hi]
  simp [moveHead,moveInput]
  rw [Nat.min_eq_right (by omega)]

#print axioms cmpRow_legal
#print axioms code_legal
#print axioms code_parse
#print axioms symbol_lt
#print axioms tape_length
#print axioms tape_getD
#print axioms tape_preserve
#print axioms scanned_exact
#print axioms actual_rule
#print axioms apply_cmp
#print axioms start_step
#print axioms input_at
#print axioms match_step
#print axioms equal_end_step
#print axioms mismatch_step
end ATG.PaperII.Comparator

namespace ATG.PaperII.Comparator
open PaperI.Native ATG.PaperII.Loader

/-- Executable first-mismatch prefix length, including the shorter-word
boundary without any oracle. -/
def common : Bits → Bits → Nat
  | b::bs,c::cs => if b=c then common bs cs+1 else 0
  | _,_ => 0

theorem common_bounds (key F : Bits) :
    common key F≤key.length ∧ common key F≤F.length := by
  induction key generalizing F with
  | nil => simp [common]
  | cons b bs ih =>
    cases F with
    | nil => simp [common]
    | cons c cs =>
      have h := ih cs
      by_cases he : b=c <;> simp [common,he] <;> omega

theorem common_prefix (key F : Bits) (i : Nat) (hi : i<common key F) :
    ∃ b, key[i]?=some b ∧ F[i]?=some b := by
  induction key generalizing F i with
  | nil => simp [common] at hi
  | cons b bs ih =>
    cases F with
    | nil => simp [common] at hi
    | cons c cs =>
      by_cases he : b=c
      · subst c
        cases i with
        | zero => exact ⟨b,rfl,rfl⟩
        | succ i =>
          have hj : i<common bs cs := by simp [common] at hi; omega
          exact ih cs i hj
      · simp [common,he] at hi

theorem common_boundary (key F : Bits) :
    (key=F ∧ key[common key F]?=none ∧ F[common key F]?=none) ∨
      (key≠F ∧ key[common key F]?≠F[common key F]?) := by
  induction key generalizing F with
  | nil =>
    cases F with
    | nil => simp [common]
    | cons c cs => simp [common]
  | cons b bs ih =>
    cases F with
    | nil => simp [common]
    | cons c cs =>
      by_cases he : b=c
      · subst c
        rcases ih cs with ⟨he,hk,hf⟩ | ⟨hne,hbd⟩
        · left
          exact ⟨congrArg (List.cons b) he,by simpa [common] using hk,by simpa [common] using hf⟩
        · right
          exact ⟨by simpa using hne,by simpa [common] using hbd⟩
      · right
        simp [common,he]

/-- Checked chronological comparison states, beginning after the one actual
input-sentinel step. -/
def cmpRows (key : Bits) (T i : Nat) : Nat → List Config
  | 0 => [cfg key T 1 i (i+1)]
  | n+1 => cfg key T 1 i (i+1) :: cmpRows key T (i+1) n

theorem cmpRows_getD (key : Bits) (T i n j : Nat) (hj : j≤n) (d : Config) :
    (cmpRows key T i n).getD j d = cfg key T 1 (i+j) (i+j+1) := by
  induction n generalizing i j with
  | zero =>
    have he : j=0 := by omega
    subst j
    simp [cmpRows]
  | succ n ih =>
    cases j with
    | zero => simp [cmpRows]
    | succ j =>
      simpa [cmpRows,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ih (i+1) j (by omega)

theorem matching_chain (key F : Bits) (T i n : Nat)
    (hT : key.length≤T) (hi : i+n≤common key F) :
    makeChain (step .decision (some code) F) (cfg key T 1 i (i+1)) n =
      cmpRows key T i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h := common_bounds key F
    have hj : i<common key F := by omega
    rcases common_prefix key F i hj with ⟨b,hw,hf⟩
    rw [makeChain,match_step key F T i hT (by omega) (by omega) b hw hf,cmpRows]
    rw [ih (i+1) (by omega)]

/-- Exact native chronological prefix after the sentinel step, for any
common-prefix length k. -/
theorem compare_prefix (key F : Bits) (T k : Nat)
    (hT : key.length≤T) (hk : k≤common key F) :
    makeChain (step .decision (some code) F) (cfg key T 0 0 0) (k+1) =
      cfg key T 0 0 0 :: cmpRows key T 0 k := by
  rw [makeChain,start_step key F T hT,matching_chain key F T 0 k hT (by omega)]

theorem compare_prefix_index (key F : Bits) (T k j : Nat)
    (hT : key.length≤T) (hk : k≤common key F) (hj : j≤k+1) (d : Config) :
    (makeChain (step .decision (some code) F) (cfg key T 0 0 0) (k+1)).getD j d =
      if j=0 then cfg key T 0 0 0 else cfg key T 1 (j-1) j := by
  rw [compare_prefix key F T k hT hk]
  cases j with
  | zero => simp
  | succ j =>
    change (cmpRows key T 0 k).getD j d = cfg key T 1 j (j+1)
    rw [cmpRows_getD key T 0 k j (by omega)]
    simp

def elapsed (key F : Bits) : Nat := common key F+2
def cmpTrace (key F : Bits) (T : Nat) : List Config :=
  makeChain (step .decision (some code) F) (cfg key T 0 0 0) (elapsed key F)

/-- Actual final comparator state, with no promise of equality supplied.
The true timeout-free answer is determined by its first differing symbol. -/
theorem cmpTrace_last (key F : Bits) (T : Nat) (hT : key.length≤T) :
    (cmpTrace key F T).getD (elapsed key F) (cfg key T 0 0 0) =
      cfg key T (if key=F then 2 else 3) (common key F) (common key F+1) := by
  let k:=common key F
  let f:=step .decision (some code) F
  let c:=cfg key T 0 0 0
  have h := compare_prefix_index key F T k (k+1) hT (Nat.le_refl _) (by omega) c
  have h' : (makeChain f c (k+1)).getD (k+1) c=cfg key T 1 k (k+1) := by simpa using h
  have hbound := common_bounds key F
  have htail : f (cfg key T 1 k (k+1)) =
      cfg key T (if key=F then 2 else 3) k (k+1) := by
    rcases common_boundary key F with ⟨he,hw,hf⟩ | ⟨he,hn⟩
    · rw [if_pos he]
      exact equal_end_step key F T k hT (by omega) hbound.2 hw hf
    · rw [if_neg he]
      exact mismatch_step key F T k hT (by omega) hbound.2 hn
  change (makeChain f c (k+2)).getD (k+2) c = _
  rw [show k+2=k+1+1 by omega,makeChain_splice f c (k+1) 1,h']
  have hlen : ((makeChain f c (k+1)).take (k+1)).length=k+1 := by
    simp [List.length_take,makeChain_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hlen,
    Nat.add_sub_cancel_left]
  simp [makeChain,htail,k]

theorem cmpTrace_live (key F : Bits) (T j : Nat) (hT : key.length≤T)
    (hj : j<elapsed key F) :
    ((cmpTrace key F T).getD j (cfg key T 0 0 0)).state<code.q := by
  have hJ : j≤common key F+1 := by unfold elapsed at hj; omega
  unfold cmpTrace
  rw [makeChain_getD_at _ _ _ _ _ (by omega)]
  rw [←makeChain_getD_at (step .decision (some code) F) (cfg key T 0 0 0)
    (cfg key T 0 0 0) (common key F+1) j hJ]
  rw [compare_prefix_index key F T (common key F) j hT (Nat.le_refl _) hJ]
  split <;> simp [cfg,code]

theorem cmpTrace_elapsed (key F : Bits) :
    elapsed key F ≤ min key.length F.length+2 := by
  have h := common_bounds key F
  unfold elapsed
  omega

#print axioms common_bounds
#print axioms common_prefix
#print axioms common_boundary
#print axioms cmpRows_getD
#print axioms matching_chain
#print axioms compare_prefix
#print axioms compare_prefix_index
#print axioms cmpTrace_last
#print axioms cmpTrace_live
#print axioms cmpTrace_elapsed
end ATG.PaperII.Comparator

namespace ATG.PaperII.Comparator
open PaperI.Native ATG.PaperII.Loader

/-- A literal-key loader ends with its head at the blank cell just after
the key. This real finite rewind prefix restores origin in n moves without
altering the key; the fixed 2-state comparator follows. -/
def rewindRow (key : Bits) (i : Nat) : Row :=
  ⟨i+1,actions (symbol key (key.length-i)) 1 0⟩
def rewindCode (key : Bits) : Code :=
  ⟨key.length+code.q,
    (List.range (key.length*scans .decision)).map (fun j=>rewindRow key (j/scans .decision)) ++
      code.rows.map (shiftRow key.length)⟩

theorem rewindRow_legal (key : Bits) (i q : Nat) (h : i<q) :
    rowOK .decision q (rewindRow key i)=true := by
  apply (rowOK_iff _ _ _).mpr
  have hb := symbol_lt key (key.length-i)
  simp [rewindRow,actions,fields]; omega

theorem rewindCode_legal (key : Bits) : Legal .decision (rewindCode key) := by
  have h:=code_legal
  refine ⟨by simp [rewindCode,code],?_,?_⟩
  · simp [rewindCode,h.2.1,Nat.add_mul]
  · intro r hr
    simp only [rewindCode,List.mem_append,List.mem_map,List.mem_range] at hr
    rcases hr with ⟨j,hj,rfl⟩ | ⟨r,hr,rfl⟩
    · apply rewindRow_legal
      have hdiv : j/scans .decision<key.length :=
        (Nat.div_lt_iff_lt_mul (by decide : scans .decision>0)).mpr hj
      change j/scans .decision<key.length+code.q
      omega
    · exact shiftRow_legal _ _ _ (h.2.2 _ hr)

def rewindCfg (key : Bits) (T i : Nat) : Config :=
  cfg key T i (key.length-i) 0

theorem rewind_rule (key F : Bits) (T i : Nat) (hk : key.length≤T) (hi : i<key.length) :
    actualRule .decision (rewindCode key) F (rewindCfg key T i)=rewindRow key i := by
  let j:=rowIndex .decision i (inputSymbol F 0) [symbol key (key.length-i),0,0,0,0]
  have hidx : rowIndex .decision (rewindCfg key T i).state
      (inputSymbol F (rewindCfg key T i).inputHead)
      (scannedWork .decision (rewindCfg key T i))=j := by
    unfold rewindCfg
    rw [scanned_exact key T i (key.length-i) 0 hk]
    rfl
  have hj : j<key.length*scans .decision := by
    apply rowIndex_bound _ _ _ _ _ hi (inputSymbol_bound _ _) (by rfl)
    have hv:=symbol_lt key (key.length-i)
    simp; omega
  have hdiv : j/scans .decision=i := by
    dsimp [j,rowIndex,scanCode]
    simp [decision_scans,inputSymbol]
    have hv:=symbol_lt key (key.length-i)
    omega
  unfold actualRule rewindCode
  rw [hidx]
  change ((List.range (key.length*scans .decision)).map
    (fun j=>rewindRow key (j/scans .decision)) ++ code.rows.map (shiftRow key.length)).getD j _ = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hj)]
  simp only [List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some,hdiv]

theorem rewind_next (key F : Bits) (T i : Nat) (hk : key.length≤T) (hi : i<key.length) :
    step .decision (some (rewindCode key)) F (rewindCfg key T i)=rewindCfg key T (i+1) := by
  rw [step]
  have hs : (rewindCfg key T i).state<(rewindCode key).q := by
    change i<key.length+code.q
    omega
  rw [if_pos hs,rewind_rule key F T i hk hi]
  change applyRow .decision F (cfg key T i (key.length-i) 0)
    ⟨i+1,actions (symbol key (key.length-i)) 1 0⟩ = _
  rw [apply_cmp key F T i (key.length-i) 0 (i+1) 1 0 hk (by omega)]
  simp [rewindCfg,moveHead,moveInput]
  rw [show key.length-i-1=key.length-(i+1) by omega]

def rewindRows (key : Bits) (T i : Nat) : Nat → List Config
  | 0 => [rewindCfg key T i]
  | n+1 => rewindCfg key T i :: rewindRows key T (i+1) n

theorem rewind_chain (key F : Bits) (T i n : Nat)
    (hk : key.length≤T) (hi : i+n≤key.length) :
    makeChain (step .decision (some (rewindCode key)) F) (rewindCfg key T i) n =
      rewindRows key T i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,rewind_next key F T i hk (by omega),rewindRows,ih (i+1) (by omega)]

theorem rewindRows_getD (key : Bits) (T i n j : Nat) (hj : j≤n) (d : Config) :
    (rewindRows key T i n).getD j d=rewindCfg key T (i+j) := by
  induction n generalizing i j with
  | zero =>
    have he : j=0 := by omega
    subst j; simp [rewindRows]
  | succ n ih =>
    cases j with
    | zero => simp [rewindRows]
    | succ j =>
      simpa [rewindRows,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ih (i+1) j (by omega)

theorem rewindRows_length (key : Bits) (T i n : Nat) :
    (rewindRows key T i n).length=n+1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [rewindRows,ih]

theorem rewind_shifted_row (key : Bits) (j : Nat) (hj : j<code.rows.length) :
    (rewindCode key).rows.getD (key.length*scans .decision+j)
      (defaultRow (rewindCode key).q) =
      shiftRow key.length (code.rows.getD j (defaultRow code.q)) := by
  unfold rewindCode
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp),List.length_map,List.length_range,
    Nat.add_sub_cancel_left]
  simp [List.getElem?_eq_getElem hj]

theorem rewind_shifted_rule (key F : Bits) (c : Config)
    (hs : c.state<code.q) (hw : ∀ a∈scannedWork .decision c,a<3) :
    actualRule .decision (rewindCode key) F (shiftConfig key.length c) =
      shiftRow key.length (actualRule .decision code F c) := by
  let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hj : j<code.rows.length := by
    rw [code_legal.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hrow : rowIndex .decision (shiftConfig key.length c).state
      (inputSymbol F (shiftConfig key.length c).inputHead)
      (scannedWork .decision (shiftConfig key.length c))=
      key.length*scans .decision+j := by
    simp [shiftConfig,scannedWork,rowIndex,j,Nat.add_mul,Nat.add_assoc]
  unfold actualRule
  rw [hrow,rewind_shifted_row key j hj]

theorem rewound_step (key F : Bits) (c : Config)
    (hw : ∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (rewindCode key)) F (shiftConfig key.length c)=
      shiftConfig key.length (step .decision (some code) F c) := by
  by_cases hs : c.state<code.q
  · have hs' : (shiftConfig key.length c).state<(rewindCode key).q := by
      simp [shiftConfig,rewindCode,hs]
    simp only [step,hs,hs',if_pos]
    rw [rewind_shifted_rule key F c hs hw]
    rfl
  · have hs' : (rewindCode key).q≤(shiftConfig key.length c).state := by
      simp [shiftConfig,rewindCode]; omega
    rw [terminal_frozen hs',terminal_frozen (Nat.le_of_not_gt hs)]

theorem rewound_chain (key F : Bits) (c : Config) (T i n : Nat)
    (hi : PaperI.Native.Inv .decision (some code) F T i c) :
    makeChain (step .decision (some (rewindCode key)) F) (shiftConfig key.length c) n =
      (makeChain (step .decision (some code) F) c n).map (shiftConfig key.length) := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,makeChain,List.map_cons,rewound_step key F c (inv_scanned hi)]
    rw [ih _ (i+1) (inv_step code_parse hi)]

theorem comparator_initial_inv (key F : Bits) (T : Nat) (hk : key.length≤T) :
    PaperI.Native.Inv .decision (some code) F T 0 (cfg key T 0 0 0) := by
  unfold PaperI.Native.Inv
  refine ⟨by simp [cfg,codeQ],by simp [cfg],rfl,?_,rfl,?_,by simp [cfg]⟩
  · simp [cfg]
  · intro xs hx
    simp [cfg] at hx
    rcases hx with rfl | rfl
    · refine ⟨tape_length key T hk,?_⟩
      intro a ha
      change a∈key.map trit++List.replicate (T+1-key.length) 0 at ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_map.mp ha with ⟨b,_,rfl⟩
        exact trit_lt _
      · have hh := (List.mem_replicate.mp ha).2
        omega
    · simp [List.mem_replicate]

theorem rewind_whole_chain (key F : Bits) (T : Nat) (hk : key.length≤T) :
    makeChain (step .decision (some (rewindCode key)) F) (rewindCfg key T 0)
      (key.length+elapsed key F) =
    (rewindRows key T 0 key.length).take key.length ++
      (cmpTrace key F T).map (shiftConfig key.length) := by
  rw [makeChain_splice,rewind_chain key F T 0 key.length hk (by omega)]
  rw [rewindRows_getD key T 0 key.length key.length (Nat.le_refl _) _]
  have hc : rewindCfg key T (0+key.length)=shiftConfig key.length (cfg key T 0 0 0) := by
    simp [rewindCfg,cfg,shiftConfig]
  rw [hc]
  exact congrArg ((rewindRows key T 0 key.length).take key.length ++ ·)
    (rewound_chain key F (cfg key T 0 0 0) T 0 (elapsed key F) (comparator_initial_inv key F T hk))

#print axioms rewindRow_legal
#print axioms rewindCode_legal
#print axioms rewind_rule
#print axioms rewind_next
#print axioms rewind_chain
#print axioms rewindRows_getD
#print axioms rewindRows_length
#print axioms rewind_shifted_row
#print axioms rewind_shifted_rule
#print axioms rewound_step
#print axioms rewound_chain
#print axioms comparator_initial_inv
#print axioms rewind_whole_chain
end ATG.PaperII.Comparator

namespace ATG.PaperII.Comparator
open PaperI.Native ATG.PaperII.Loader

def rewindElapsed (key F : Bits) : Nat := key.length+elapsed key F
def rewindTrace (key F : Bits) (T : Nat) : List Config :=
  makeChain (step .decision (some (rewindCode key)) F) (rewindCfg key T 0)
    (rewindElapsed key F)

theorem rewindTrace_left (key F : Bits) (T j : Nat) (hk : key.length≤T) (hj : j<key.length) :
    (rewindTrace key F T).getD j (rewindCfg key T 0)=rewindCfg key T j := by
  unfold rewindTrace rewindElapsed
  rw [rewind_whole_chain key F T hk,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [List.length_take,rewindRows_length]; omega),
    List.getElem?_take]
  simp only [hj,if_pos]
  simpa only [Nat.zero_add,List.getD_eq_getElem?_getD] using
    rewindRows_getD key T 0 key.length j (by omega) (rewindCfg key T 0)

theorem rewindTrace_right (key F : Bits) (T j : Nat) (hk : key.length≤T) (hj : j≤elapsed key F) :
    (rewindTrace key F T).getD (key.length+j) (rewindCfg key T 0) =
      shiftConfig key.length ((cmpTrace key F T).getD j (cfg key T 0 0 0)) := by
  unfold rewindTrace rewindElapsed
  rw [rewind_whole_chain key F T hk,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp [List.length_take,rewindRows_length]),
    List.length_take,rewindRows_length,Nat.min_eq_left (by omega),Nat.add_sub_cancel_left]
  have hl : (cmpTrace key F T).length=elapsed key F+1 := makeChain_length _ _ _
  simp [List.getElem?_eq_getElem (by omega : j<(cmpTrace key F T).length)]

theorem rewindTrace_live (key F : Bits) (T j : Nat) (hk : key.length≤T)
    (hj : j<rewindElapsed key F) :
    ((rewindTrace key F T).getD j (rewindCfg key T 0)).state<(rewindCode key).q := by
  by_cases hpre : j<key.length
  · rw [rewindTrace_left key F T j hk hpre]
    change j<key.length+code.q
    omega
  · have hpost : j-key.length<elapsed key F := by unfold rewindElapsed at hj; omega
    have hEq : j=key.length+(j-key.length) := by omega
    rw [hEq,rewindTrace_right key F T (j-key.length) hk (by omega)]
    change key.length+((cmpTrace key F T).getD (j-key.length) (cfg key T 0 0 0)).state<
      key.length+code.q
    exact Nat.add_lt_add_left (cmpTrace_live key F T (j-key.length) hk hpost) _

theorem rewindTrace_last (key F : Bits) (T : Nat) (hk : key.length≤T) :
    ((rewindTrace key F T).getD (rewindElapsed key F) (rewindCfg key T 0)).state =
      key.length+(if key=F then 2 else 3) := by
  unfold rewindElapsed
  rw [rewindTrace_right key F T (elapsed key F) hk (Nat.le_refl _),cmpTrace_last key F T hk]
  rfl

theorem literal_rewind_entry (key : Bits) (T : Nat) (_hk : key.length≤T) :
    {loadingConfig key T key.length with state:=0}=rewindCfg key T 0 := by
  simp [loadingConfig,rewindCfg,cfg,tapeLoaded,tape]

/-- A full, physically emitted native decision code for equality with an
arbitrary literal key. Unlike the staged evaluator, this is a single real
972-row-per-live-state controller, and both verdicts are checked. -/
def literalComparator (key : Bits) : Code := loader key (rewindCode key)
def literalTime (key F : Bits) : Nat := key.length+rewindElapsed key F

theorem literalComparator_parse (key : Bits) :
    parseMarked .decision (markedCode .decision (literalComparator key))=
      some (literalComparator key) :=
  loader_parse key (rewindCode key) (rewindCode_legal key)

theorem literalComparator_first (key F : Bits) :
    ∃ Z z,
      firstTerminalRows .decision (literalComparator key) F (literalTime key F) Z ∧
      checkPackedTrace .decision (markedCode .decision (literalComparator key))
        (mark F) (literalTime key F) z=true ∧
      (Z.getD (literalTime key F)
        (initial .decision (some (literalComparator key)) (literalTime key F))).state=
      (if key=F then (literalComparator key).q else (literalComparator key).q+1) := by
  let t:=rewindElapsed key F
  let T:=key.length+t
  have ht : t>0 := by dsimp [t,rewindElapsed,elapsed]; omega
  have hk : key.length≤T := by dsimp [T]; omega
  have hLive : ∀ j<t,
    ((makeChain (step .decision (some (rewindCode key)) F)
      {loadingConfig key T key.length with state:=0} t).getD j
        {loadingConfig key T key.length with state:=0}).state<(rewindCode key).q := by
    intro j hj
    rw [literal_rewind_entry key T hk]
    exact rewindTrace_live key F T j hk hj
  have hlastEq : ((makeChain (step .decision (some (rewindCode key)) F)
      {loadingConfig key T key.length with state:=0} t).getD t
        {loadingConfig key T key.length with state:=0}).state=
          key.length+(if key=F then 2 else 3) := by
    rw [literal_rewind_entry key T hk]
    exact rewindTrace_last key F T hk
  have hLast : ((makeChain (step .decision (some (rewindCode key)) F)
      {loadingConfig key T key.length with state:=0} t).getD t
        {loadingConfig key T key.length with state:=0}).state=(rewindCode key).q ∨
    ((makeChain (step .decision (some (rewindCode key)) F)
      {loadingConfig key T key.length with state:=0} t).getD t
        {loadingConfig key T key.length with state:=0}).state=(rewindCode key).q+1 := by
    rw [hlastEq]
    by_cases he : key=F <;> simp [he,rewindCode,code,Nat.add_assoc]
  rcases compiled_first_terminal key (rewindCode key) F t
    (rewindCode_legal key) ht hLive hLast with ⟨Z,z,hZ,hz,hstate⟩
  refine ⟨Z,z,hZ,hz,?_⟩
  change (Z.getD T (initial .decision (some (literalComparator key)) T)).state=
    (if key=F then (literalComparator key).q else (literalComparator key).q+1)
  change (Z.getD T (initial .decision (some (literalComparator key)) T)).state=
    key.length+((makeChain (step .decision (some (rewindCode key)) F)
      {loadingConfig key T key.length with state:=0} t).getD t
        {loadingConfig key T key.length with state:=0}).state at hstate
  rw [hstate,hlastEq]
  by_cases he : key=F <;> simp [literalComparator,loader,rewindCode,code,he,Nat.add_assoc]

theorem literalComparator_elapsed (key F : Bits) :
    literalTime key F ≤ 2*key.length+min key.length F.length+2 := by
  have h:=cmpTrace_elapsed key F
  unfold literalTime rewindElapsed
  omega

theorem literalComparator_size (key : Bits) :
    let q:=2*key.length+2
    (markedCode .decision (literalComparator key)).length≤q+2+972*q*(q+24) := by
  intro q
  have h := loader_code_polynomial key (rewindCode key) (rewindCode_legal key)
  change (markedCode .decision (literalComparator key)).length ≤ _
  have hq : key.length+(rewindCode key).q=q := by simp [q,rewindCode,code]; omega
  rw [hq] at h
  exact h

#print axioms rewindTrace_left
#print axioms rewindTrace_right
#print axioms rewindTrace_live
#print axioms rewindTrace_last
#print axioms literal_rewind_entry
#print axioms literalComparator_parse
#print axioms literalComparator_first
#print axioms literalComparator_elapsed
#print axioms literalComparator_size
end ATG.PaperII.Comparator

namespace ATG.PaperII.Comparator
open PaperI.Native ATG.PaperII.Loader

theorem pow_linear_bound (b k : Nat) (hb : 2≤b) :
    b+k≤b^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1≤b^(k+1) := by omega
    rw [Nat.pow_succ]
    have hm := Nat.mul_le_mul_left (b^(k+1)) hb
    omega

/-- One actual ordinary degree for each literal comparator code, valid on
every input. Degree grows with the hardwired key, not with the queried word. -/
def literalDegree (key : Bits) : Nat := 2*key.length+1

theorem literalComparator_clock (key F : Bits) :
    literalTime key F≤(F.length+2)^literalDegree key := by
  have h := literalComparator_elapsed key F
  have hh := pow_linear_bound (F.length+2) (2*key.length) (by omega)
  unfold literalDegree
  omega

/-- Genuine all-input conventional terminal behavior for the literal-key
language: both actual first terminal polarities plus checked ordinary clock.
This is equality-to-one-key, not a SAT decision theorem. -/
theorem literalComparator_term (key F : Bits) :
    ∃ Z z cert vals,
      Term (literalComparator key) F (literalDegree key) (literalTime key F) Z vals ∧
      checkPackedTrace .decision (markedCode .decision (literalComparator key))
        (mark F) (literalTime key F) z=true ∧
      checkPackedClock (F.length+2) (literalTime key F) (literalDegree key) cert=true ∧
      (Z.getD (literalTime key F)
        (initial .decision (some (literalComparator key)) (literalTime key F))).state=
      (if key=F then (literalComparator key).q else (literalComparator key).q+1) := by
  rcases literalComparator_first key F with ⟨Z,z,hZ,hz,hv⟩
  have hclock := literalComparator_clock key F
  have hd : 0<literalDegree key := by unfold literalDegree; omega
  have ht : 1≤literalTime key F := by unfold literalTime rewindElapsed elapsed; omega
  rcases (term_clock_exact (literalComparator key) F (literalDegree key) (literalTime key F) Z).mpr
    ⟨hd,hZ,hclock⟩ with ⟨vals,hvals⟩
  rcases packedClock_exists (by omega) ht hclock with ⟨cert,hcert⟩
  exact ⟨Z,z,cert,vals,hvals,hz,hcert,hv⟩

#print axioms pow_linear_bound
#print axioms literalComparator_clock
#print axioms literalComparator_term
end ATG.PaperII.Comparator

namespace ATG.PaperII.Comparator
open PaperI.Native ATG.PaperII.Loader

/-! Native branch relocation: replace the two terminal destinations of a
checked subroutine by two live continuation states of a larger table.
Actions and every earlier physical configuration are preserved. -/
def branchDest (q yes no s : Nat) : Nat :=
  if s=q then yes else if s=q+1 then no else s
def branchRow (q yes no : Nat) (r : Row) : Row :=
  ⟨branchDest q yes no r.dest,r.actions⟩
def branchCfg (q yes no : Nat) (c : Config) : Config :=
  {c with state:=branchDest q yes no c.state}
def branchCode (C D : Code) (yes no : Nat) : Code :=
  ⟨C.q+D.q,C.rows.map (branchRow C.q (C.q+yes) (C.q+no)) ++
    D.rows.map (shiftRow C.q)⟩

theorem branch_live_id (q yes no : Nat) (c : Config) (hs : c.state<q) :
    branchCfg q yes no c=c := by
  unfold branchCfg branchDest
  rw [if_neg (by omega),if_neg (by omega)]

theorem branch_code_legal (C D : Code) (yes no : Nat)
    (hc : Legal .decision C) (hd : Legal .decision D) (hy : yes<D.q) (hn : no<D.q) :
    Legal .decision (branchCode C D yes no) := by
  refine ⟨by have := hc.1; simp [branchCode]; omega,?_,?_⟩
  · simp [branchCode,hc.2.1,hd.2.1,Nat.add_mul]
  · intro r hr
    simp only [branchCode,List.mem_append,List.mem_map] at hr
    rcases hr with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · rcases (rowOK_iff _ _ _).mp (hc.2.2 _ hr) with ⟨he,hl,ha⟩
      refine (rowOK_iff _ _ _).mpr ⟨?_,hl,ha⟩
      simp only [branchCode,branchRow,branchDest]
      by_cases h0 : r.dest=C.q
      · rw [if_pos h0]; omega
      · rw [if_neg h0]
        by_cases h1 : r.dest=C.q+1
        · rw [if_pos h1]; omega
        · rw [if_neg h1]; omega
    · exact shiftRow_legal _ _ _ (hd.2.2 _ hr)

theorem branch_rule (C D : Code) (F : Bits) (c : Config) (yes no : Nat)
    (hc : Legal .decision C) (hs : c.state<C.q)
    (hw : ∀ a∈scannedWork .decision c,a<3) :
    actualRule .decision (branchCode C D yes no) F c=
      branchRow C.q (C.q+yes) (C.q+no) (actualRule .decision C F c) := by
  let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hj : j<C.rows.length := by
    rw [hc.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  unfold actualRule branchCode
  change (C.rows.map (branchRow C.q (C.q+yes) (C.q+no)) ++ D.rows.map (shiftRow C.q)).getD j _ =
    branchRow C.q (C.q+yes) (C.q+no) (C.rows.getD j _)
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hj)]
  simp [List.getElem?_eq_getElem hj,List.getD_eq_getElem?_getD]

theorem branch_step (C D : Code) (F : Bits) (c : Config) (yes no : Nat)
    (hc : Legal .decision C) (hs : c.state<C.q)
    (hw : ∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (branchCode C D yes no)) F c=
      branchCfg C.q (C.q+yes) (C.q+no) (step .decision (some C) F c) := by
  have hs' : c.state<(branchCode C D yes no).q := by simp [branchCode]; omega
  simp only [step,hs,hs',if_pos]
  rw [branch_rule C D F c yes no hc hs hw]
  rfl

/-- Preserve the actual trajectory through the unique first exit, with
only the last state redirected to the appropriate live continuation. -/
theorem branch_chain (C D : Code) (F : Bits) (c : Config) (yes no T i t : Nat)
    (hc : Legal .decision C)
    (hi : PaperI.Native.Inv .decision (some C) F T i c)
    (hl : ∀ j<t, ((makeChain (step .decision (some C) F) c t).getD j c).state<C.q)
    (hzero : c.state<C.q) :
    makeChain (step .decision (some (branchCode C D yes no)) F) c t =
      (makeChain (step .decision (some C) F) c t).map
        (branchCfg C.q (C.q+yes) (C.q+no)) := by
  induction t generalizing i c with
  | zero =>
    simp [makeChain,branch_live_id C.q (C.q+yes) (C.q+no) c hzero]
  | succ t ih =>
    rw [makeChain,makeChain,List.map_cons]
    rw [branch_live_id C.q (C.q+yes) (C.q+no) c hzero,branch_step C D F c yes no hc hzero (inv_scanned hi)]
    cases t with
    | zero => rfl
    | succ t =>
      have hn : (step .decision (some C) F c).state<C.q := by
        exact hl 1 (by omega)
      rw [branch_live_id C.q (C.q+yes) (C.q+no) _ hn]
      apply congrArg (List.cons c)
      apply ih _ (i+1) (inv_step (serialize_exact .decision C hc) hi) _ hn
      intro j hj
      have hh := hl (j+1) (by omega)
      change ((makeChain _ _ (t+1)).getD j c).state<C.q at hh
      rw [makeChain_getD_at _ _ c _ _ (by omega)] at hh
      rw [makeChain_getD_at _ _ _ _ _ (by omega)]
      exact hh

#print axioms branch_live_id
#print axioms branch_code_legal
#print axioms branch_rule
#print axioms branch_step
#print axioms branch_chain
end ATG.PaperII.Comparator

namespace ATG.PaperII.Comparator
open PaperI.Native ATG.PaperII.Loader

/-- Genuine dynamic equality dispatch: the composite code is independent
of the preloaded key. At the first comparison exit it enters the specified
YES/NO live continuation state, not a fabricated oracle verdict. -/
theorem compare_dispatch (D : Code) (yes no : Nat) (key F : Bits) (T : Nat)
    (hD : Legal .decision D) (hy : yes<D.q) (hn : no<D.q) (hk : key.length≤T) :
    let C:=branchCode code D yes no
    let c:=cfg key T 0 0 0
    let t:=elapsed key F
    let Z:=makeChain (step .decision (some C) F) c t
    parseMarked .decision (markedCode .decision C)=some C ∧
    (∀ j<t,(Z.getD j c).state<code.q) ∧
    (Z.getD t c).state=code.q+(if key=F then yes else no) := by
  intro C c t Z
  have hp := serialize_exact _ _ (branch_code_legal code D yes no code_legal hD hy hn)
  have hc := branch_chain code D F c yes no T 0 t code_legal
      (comparator_initial_inv key F T hk)
      (fun j hj => cmpTrace_live key F T j hk hj)
      (by change 0<2; decide)
  have hZ : Z=(cmpTrace key F T).map
      (branchCfg code.q (code.q+yes) (code.q+no)) := hc
  have hlen : (cmpTrace key F T).length=t+1 := makeChain_length _ _ _
  have hrow (j : Nat) (hj : j≤t) :
      Z.getD j c=branchCfg code.q (code.q+yes) (code.q+no) ((cmpTrace key F T).getD j c) := by
    rw [hZ]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j<(cmpTrace key F T).length)]
  refine ⟨hp,?_,?_⟩
  · intro j hj
    rw [hrow j (by omega),branch_live_id _ _ _ _ (cmpTrace_live key F T j hk hj)]
    exact cmpTrace_live key F T j hk hj
  · rw [hrow t (Nat.le_refl _)]
    change (branchCfg code.q (code.q+yes) (code.q+no)
      ((cmpTrace key F T).getD (elapsed key F) (cfg key T 0 0 0))).state=_
    rw [cmpTrace_last key F T hk]
    by_cases he : key=F <;> simp [branchCfg,branchDest,code,cfg,he]

#print axioms compare_dispatch
end ATG.PaperII.Comparator
