import FirstTerminalNative
/-! Fresh exact native deadline/timeout adapter. The physical padding
lemmas here are the original pinned PaperIIFairProducer statements and
proofs, copied to avoid its enormous transitive import tree. -/
namespace ATG.PaperII.CanonicalDeadline1284
open PaperI PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.PositiveNativeRecord1276.Standalone

def pad (c : Config) (extra : Nat) : Config :=
  {c with workCells:=c.workCells.map (fun xs=>xs++List.replicate extra 0)}

theorem rep_cat (a b : Nat) :
    (List.replicate a (0:Nat))++List.replicate b 0=List.replicate (a+b) 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append,ih,show a+1+b=(a+b)+1 by omega,List.replicate_succ]

theorem pad_initial (k : Kind) (P : Code) (T extra : Nat) :
    pad (initial k (some P) T) extra=initial k (some P) (T+extra) := by
  simp [pad,initial,List.map_replicate,show T+1+extra=T+extra+1 by omega]

theorem pad_cell (c : Config) (extra j : Nat) (hj:j<c.workCells.length) :
    (pad c extra).workCells.getD j []=c.workCells.getD j []++List.replicate extra 0 := by
  simp [pad,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (by simpa using hj : j<(c.workCells.map (fun xs=>xs++List.replicate extra 0)).length)]

theorem pad_scan (k : Kind) (P : Code) (F : Bits) (T i extra : Nat) (c : Config)
    (hi:PaperI.Native.Inv k (some P) F T i c) (ht:i≤T) :
    scannedWork k (pad c extra)=scannedWork k c := by
  unfold scannedWork
  apply List.map_congr_left
  intro j hj
  have hjt:=List.mem_range.mp hj
  obtain ⟨_,_,hh,hb,hc,hval,_⟩:=hi
  have hjc:j<c.workCells.length:=by omega
  have hjh:j<c.workHeads.length:=by omega
  have hhead:=hb (c.workHeads.getD j 0) (getD_mem hjh)
  have hcell: (c.workCells.getD j []).length=T+1 := (hval _ (getD_mem hjc)).1
  have hlt:c.workHeads.getD j 0<(c.workCells.getD j []).length:=by omega
  rw [pad_cell c extra j hjc]
  change (c.workCells.getD j []++List.replicate extra 0).getD (c.workHeads.getD j 0) 0 = _
  have hlt':c.workHeads[j]?.getD 0<(c.workCells[j]?.getD []).length:=by simpa only [List.getD_eq_getElem?_getD] using hlt
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hlt']

theorem pad_apply (k : Kind) (P : Code) (F : Bits) (T i extra : Nat) (c : Config) (r : Row)
    (hi:PaperI.Native.Inv k (some P) F T i c) (ht:i≤T) :
    applyRow k F (pad c extra) r=pad (applyRow k F c r) extra := by
  simp only [applyRow,pad]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  have hjt:=List.mem_range.mp hj
  obtain ⟨_,_,hh,hb,hc,hval,_⟩:=hi
  have hjc:j<c.workCells.length:=by omega
  have hjh:j<c.workHeads.length:=by omega
  have hhead:=hb (c.workHeads.getD j 0) (getD_mem hjh)
  have hcell:(c.workCells.getD j []).length=T+1:=(hval _ (getD_mem hjc)).1
  have hlt:c.workHeads.getD j 0<(c.workCells.getD j []).length:=by omega
  change ((pad c extra).workCells.getD j []).set (c.workHeads.getD j 0) (r.actions.getD j 0)=_
  rw [pad_cell c extra j hjc,List.set_append_left _ _ hlt]
  rfl

theorem pad_step (k : Kind) (P : Code) (F : Bits) (T i extra : Nat) (c : Config)
    (hi:PaperI.Native.Inv k (some P) F T i c) (ht:i≤T) :
    step k (some P) F (pad c extra)=pad (step k (some P) F c) extra := by
  by_cases hs:c.state<P.q
  · have hsp:(pad c extra).state<P.q:=hs
    simp only [step,hs,hsp,if_pos]
    have he:actualRule k P F (pad c extra)=actualRule k P F c:=by
      unfold actualRule
      rw [pad_scan k P F T i extra c hi ht]
      rfl
    rw [he,pad_apply k P F T i extra c _ hi ht]
  · have hsp:¬(pad c extra).state<P.q:=hs
    simp only [step,hs,hsp,if_false]

theorem iterate_inv (k : Kind) (P : Code) (F : Bits) (T n : Nat)
    (hp : parseMarked k (markedCode k P)=some P) :
    PaperI.Native.Inv k (some P) F T n (iterate (step k (some P) F) (initial k (some P) T) n) := by
  induction n with
  | zero => exact initial_inv _ _ _ _
  | succ n ih => exact inv_step hp ih

theorem pad_iterate (k : Kind) (P : Code) (F : Bits) (T extra n : Nat)
    (hp : parseMarked k (markedCode k P)=some P) (hn:n≤T) :
    iterate (step k (some P) F) (initial k (some P) (T+extra)) n=
      pad (iterate (step k (some P) F) (initial k (some P) T) n) extra := by
  induction n with
  | zero => exact (pad_initial k P T extra).symm
  | succ n ih =>
    rw [iterate,iterate,ih (by omega),pad_step k P F T n extra _
      (iterate_inv k P F T n hp) (by omega)]

theorem firstTerminal_exists (f : Config→Config) (q : Nat) (c : Config) (n : Nat)
    (h:q≤(iterate f c n).state) : ∃ t,firstTerminal f q c n=some t := by
  induction n generalizing c with
  | zero =>
    have h':q≤c.state:=h
    exact ⟨0,by rw [firstTerminal,if_pos h']⟩
  | succ n ih =>
    by_cases hc:q≤c.state
    · exact ⟨0,by rw [firstTerminal,if_pos hc]⟩
    · have h':q≤(iterate f (f c) n).state:=by rw [iterate_step]; exact h
      obtain ⟨t,ht⟩:=ih (f c) h'
      exact ⟨t+1,by simp [firstTerminal,hc,ht]⟩


def runAt (A:Code) (F:Bits) (B i:Nat):Config :=
  iterate (step .decision (some A) F) (initial .decision (some A) B) i

def firstAt (A:Code) (F:Bits) (B:Nat):Option Nat :=
  firstTerminal (step .decision (some A) F) A.q (initial .decision (some A) B) B

def records (A:Code) (F:Bits) (t:Nat):List Config :=
  makeChain (step .decision (some A) F) (initial .decision (some A) t) t

def traceWord (A:Code) (F:Bits) (t:Nat):Bits :=
  packTrace .decision A.q F.length t (rankRows A.q)
    ((records A F t).map (encodeWire .decision A.q F.length t))

def boundedTime (A:Code) (F:Bits) (B:Nat):Nat := (firstAt A F B).getD 0

theorem origin_live (A:Code) (F:Bits) (B:Nat) (hA:Legal .decision A):
    (runAt A F B 0).state<A.q :=by
  have hn:A.rows≠[]:=by
    intro h
    have hl:=hA.2.1
    rw [h,decision_scans] at hl
    simp at hl
    have hp:=hA.1
    omega
  simpa [runAt,iterate,initial,hn] using hA.1

theorem horizon_state (A:Code) (F:Bits) (B t i:Nat)
    (hA:Legal .decision A) (ht:t≤B) (hi:i≤t):
    (runAt A F B i).state=(runAt A F t i).state :=by
  have h:=pad_iterate .decision A F t (B-t) i (serialize_exact _ _ hA) hi
  rw [show t+(B-t)=B by omega] at h
  have he:=congrArg Config.state h
  exact he

theorem prefix_index (A:Code) (F:Bits) (t i:Nat) (hi:i≤t):
    (records A F t).getD i (initial .decision (some A) t)=runAt A F t i:=by
  unfold records runAt
  rw [makeChain_getD_at _ _ _ _ _ hi,←iterate_chain]

theorem terminal_stays (A:Code) (F:Bits) (B i j:Nat)
    (hi:i≤j) (ht:A.q≤(runAt A F B i).state):
    runAt A F B j=runAt A F B i:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hi
  clear hi
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [Nat.add_succ,runAt,iterate]
    change step .decision (some A) F (runAt A F B (i+d))=_
    rw [ih,terminal_frozen ht]

theorem timeout_exact (A:Code) (F:Bits) (B:Nat):
    firstAt A F B=none ↔ (runAt A F B B).state<A.q:=by
  constructor
  · intro h
    by_cases hn:(runAt A F B B).state<A.q
    · exact hn
    · obtain ⟨t,ht⟩:=firstTerminal_exists (step .decision (some A) F) A.q
        (initial .decision (some A) B) B (Nat.le_of_not_gt hn)
      change firstAt A F B=some t at ht
      rw [h] at ht
      contradiction
  · intro h
    cases he:firstAt A F B with
    | none=>rfl
    | some t=>
      have hh: firstTerminal (step .decision (some A) F) A.q
          (initial .decision (some A) B) B=some t:=he
      obtain ⟨hb,ht,_⟩:=(firstTerminal_exact _ _ _ _ _).mp hh
      have hs:=terminal_stays A F B t B hb ht
      rw [hs] at h
      change A.q≤(runAt A F B t).state at ht
      omega

theorem firstAt_exact_own_horizon (A:Code) (F:Bits) (B t:Nat)
    (hA:Legal .decision A):
    firstAt A F B=some t ↔
      t≤B ∧ firstTerminalRows .decision A F t (records A F t):=by
  constructor
  · intro h
    obtain ⟨hB,hterm,hlive⟩:=(firstTerminal_exact
      (step .decision (some A) F) A.q (initial .decision (some A) B) B t).mp h
    change A.q≤(runAt A F B t).state at hterm
    have hpos:0<t:=by
      by_cases hn:0<t
      · exact hn
      · have ht:t=0:=by omega
        rw [ht] at hterm
        have h0:=origin_live A F B hA
        omega
    have hlast:=horizon_state A F B t t hA hB (Nat.le_refl _)
    have hInv:=iterate_inv .decision A F B t (serialize_exact _ _ hA)
    have hmax:(runAt A F B t).state≤A.q+1:=hInv.1
    refine ⟨hB,⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩,hpos,?_,?_⟩
    · intro i hi
      rw [prefix_index _ _ _ _ (by omega),←horizon_state _ _ _ _ _ hA hB (by omega)]
      exact hlive i hi
    · rw [prefix_index _ _ _ _ (Nat.le_refl _),←hlast]
      omega
  · rintro ⟨hB,hr⟩
    apply (firstTerminal_exact _ _ _ _ _).mpr
    refine ⟨hB,?_,?_⟩
    · have h:=hr.2.2.2
      rw [prefix_index _ _ _ _ (Nat.le_refl _),←horizon_state _ _ _ _ _ hA hB (Nat.le_refl _)] at h
      change A.q≤(runAt A F B t).state
      rcases h with h|h <;> omega
    · intro i hi
      have h:=hr.2.2.1 i hi
      rw [prefix_index _ _ _ _ (by omega),←horizon_state _ _ _ _ _ hA hB (by omega)] at h
      exact h

def cutEvent (A:Code) (F:Bits) (B d:Nat):Option Nat :=
  (firstAt A F B).filter (fun t=>decide (0<d ∧ t≤(F.length+2)^d))

/-- Exact bounded terminal and clock certificate, with no speculative
answer when time runs out or the declared external degree is insufficient. -/
theorem cutEvent_exact (A:Code) (F:Bits) (B d t:Nat) (hA:Legal .decision A):
    cutEvent A F B d=some t ↔
      t≤B ∧ ∃ W,Term A F d t (records A F t) W :=by
  unfold cutEvent
  cases h:firstAt A F B with
  | none=>
    constructor
    · intro he; contradiction
    · intro ⟨hB,W,hW⟩
      have he: firstAt A F B=some t:=
        (firstAt_exact_own_horizon A F B t hA).mpr ⟨hB,hW.2.1⟩
      rw [h] at he
      contradiction
  | some n=>
    have hn: n≤B ∧ firstTerminalRows .decision A F n (records A F n):=
      (firstAt_exact_own_horizon A F B n hA).mp h
    constructor
    · intro he
      have he' : n=t ∧ 0<d ∧ t≤(F.length+2)^d := by simpa using he
      obtain ⟨rfl,hd,hc⟩:=he'
      exact ⟨hn.1,(term_clock_exact _ _ _ _ _).mpr ⟨hd,hn.2,hc⟩⟩
    · rintro ⟨hB,W,hW⟩
      have ht:firstAt A F B=some t:=
        (firstAt_exact_own_horizon A F B t hA).mpr ⟨hB,hW.2.1⟩
      have hnt:n=t:=Option.some.inj (h.symm.trans ht)
      subst t
      have hc:0<d ∧ n≤(F.length+2)^d:=
        ⟨hW.1,((term_clock_exact _ _ _ _ _).mp ⟨W,hW⟩).2.2⟩
      simp [hc]

theorem trace_valid (A:Code) (F:Bits) (t:Nat) (hA:Legal .decision A):
    checkPackedTrace .decision (markedCode .decision A) (mark F) t (traceWord A F t)=true:=
  checked_packed_roundtrip_valid (serialize_exact _ _ hA)
    ((checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩)

/-- Critical boundary: timeout returns boundedTime=0, and nevertheless
the cropped time-zero packed trace is a valid *trace*, not a terminal
proof. Thus trace validity cannot be used as a decision verdict. -/
theorem timeout_trace_not_term (A:Code) (F:Bits) (B d:Nat) (hA:Legal .decision A)
    (hlive:(runAt A F B B).state<A.q):
    boundedTime A F B=0 ∧
    checkPackedTrace .decision (markedCode .decision A) (mark F) (boundedTime A F B)
      (traceWord A F (boundedTime A F B))=true ∧
    ¬ ∃ W,Term A F d (boundedTime A F B) (records A F (boundedTime A F B)) W:=by
  have he:boundedTime A F B=0:=by
    unfold boundedTime
    rw [(timeout_exact A F B).mpr hlive]
    rfl
  rw [he]
  refine ⟨rfl,trace_valid A F 0 hA,?_⟩
  rintro ⟨W,hW⟩
  have hp:=hW.2.1.2.1
  omega

def clockWord (b t d : Nat) : Bits :=
  packClock t d (((List.range (d+1)).map (capped b t)).map (oneHot (t+1)))

/-! Actual pinned capped-clock witness theorem, copied verbatim. -/
theorem clockWord_valid (b t d : Nat) (hb:1≤b) (ht:1≤t) (h:t≤b^d) :
    checkPackedClock b t d (clockWord b t d)=true := by
  let vs:=(List.range (d+1)).map (capped b t)
  let W:=vs.map (oneHot (t+1))
  have hv:∀ i,i≤d→vs.getD i 0=capped b t i:=by
    intro i hi
    simp [vs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega:i<d+1)]
  have hg:(clockCodec t d).good W:=by
    unfold clockCodec
    rw [listCodec_good]
    constructor
    · simp [W,vs]
    · intro w hw
      obtain ⟨a,ha,he⟩:=List.mem_map.mp hw
      rw [←he]; exact oneHot_length _ _
  have hd:decodeList (decodeHot (t+1)) W=some vs:=by
    apply decodeList_map
    intro a ha
    obtain ⟨i,_,he⟩:=List.mem_map.mp ha
    have hh:=capped_eq b t i hb ht
    have hm:=Nat.min_le_left t (b^i)
    exact decodeHot_exact.mpr ⟨by omega,rfl⟩
  have hc:ClockCert b t d (fun i=>vs.getD i 0):=by
    constructor
    · change vs.getD 0 0=1
      rw [hv _ (by omega)]
      rfl
    constructor
    · intro i hi
      change vs.getD (i+1) 0=min t (b*vs.getD i 0)
      rw [hv _ (by omega),hv _ (by omega)]
      rfl
    · change vs.getD d 0=t
      rw [hv _ (by omega)]
      exact (PaperI.capped_clock_iff b t d hb ht).mpr h
  have hu:unpackClock t d (packClock t d W)=some W:=by
    simp [unpackClock,packClock,unmark_mark,((clockCodec t d).exact_decode _ _).mpr ⟨hg,rfl⟩]
  change checkPackedClock b t d (packClock t d W)=true
  simp [checkPackedClock,hu,hd,(checkClockVals_exact _ _ _ _).mpr ⟨by simp [vs],hc⟩]


theorem cutEvent_records (A:Code) (F:Bits) (B d t:Nat) (hA:Legal .decision A)
    (he:cutEvent A F B d=some t):
    checkPackedTrace .decision (markedCode .decision A) (mark F) t (traceWord A F t)=true ∧
    checkPackedClock (F.length+2) t d (clockWord (F.length+2) t d)=true ∧
    ((records A F t).getD t (initial .decision (some A) t)).state=(runAt A F B B).state:=by
  obtain ⟨hB,W,hW⟩:=(cutEvent_exact A F B d t hA).mp he
  have ht:=hW.2.1.2.1
  have hc:=((term_clock_exact _ _ _ _ _).mp ⟨W,hW⟩).2.2
  have hstate:=hW.2.1.2.2.2
  have hstop:A.q≤(runAt A F B t).state:=by
    rw [prefix_index _ _ _ _ (Nat.le_refl _),←horizon_state _ _ _ _ _ hA hB (Nat.le_refl _)] at hstate
    rcases hstate with hh|hh <;> omega
  refine ⟨trace_valid A F t hA,clockWord_valid _ _ _ (by omega) (by omega) hc,?_⟩
  rw [prefix_index _ _ _ _ (Nat.le_refl _),←horizon_state _ _ _ _ _ hA hB (Nat.le_refl _),
    terminal_stays A F B t B hB hstop]

def cutVerdict (A:Code) (F:Bits) (B d:Nat):Option Bool :=
  (cutEvent A F B d).map (fun _=>decide ((runAt A F B B).state=A.q))

/-- The three outcomes are semantically distinct: a genuine YES, a
genuine NO, or no admissible terminal record. Notably none is not NO. -/
theorem cutVerdict_exact (A:Code) (F:Bits) (B d:Nat) (b:Bool) (hA:Legal .decision A):
    cutVerdict A F B d=some b ↔
      ∃ t, t≤B ∧ ∃ W,Term A F d t (records A F t) W ∧
      ((records A F t).getD t (initial .decision (some A) t)).state=
        (if b then A.q else A.q+1):=by
  constructor
  · intro h
    unfold cutVerdict at h
    cases he:cutEvent A F B d with
    | none=>rw [he] at h; contradiction
    | some t=>
      rw [he] at h
      have hb:decide ((runAt A F B B).state=A.q)=b:=Option.some.inj h
      obtain ⟨hB,W,hW⟩:=(cutEvent_exact A F B d t hA).mp he
      have hstate:=hW.2.1.2.2.2
      have hrec:=(cutEvent_records A F B d t hA he).2.2
      refine ⟨t,hB,W,hW,?_⟩
      cases b
      · have hn:(runAt A F B B).state≠A.q:=by simpa using hb
        simp
        rcases hstate with h0|h1
        · exact False.elim (hn (hrec.symm.trans h0))
        · exact h1
      · have hy:(runAt A F B B).state=A.q:=by simpa using hb
        simpa using hrec.trans hy
  · rintro ⟨t,hB,W,hW,hstate⟩
    have he:cutEvent A F B d=some t:=(cutEvent_exact A F B d t hA).mpr ⟨hB,W,hW⟩
    have hrec:=(cutEvent_records A F B d t hA he).2.2
    simp only [cutVerdict,he,Option.map_some,Option.some.injEq]
    rw [←hrec,hstate]
    cases b <;> simp

theorem cutVerdict_none_iff (A:Code) (F:Bits) (B d:Nat) :
    cutVerdict A F B d=none ↔ cutEvent A F B d=none:=by
  unfold cutVerdict
  cases cutEvent A F B d <;> simp

#print axioms cutEvent_records
#print axioms cutVerdict_exact
#print axioms cutVerdict_none_iff

-- Actual native decision-row controls, based on E1276's simple table.
def exampleA (q dest B d:Nat) (F:Bits):Option Bool :=
  cutVerdict (simple q dest) F B d
#eval exampleA 2 2 0 2 []
#eval exampleA 2 2 1 2 []
#eval exampleA 2 2 2 2 []
#eval exampleA 2 3 2 2 []
#eval exampleA 2 3 8 2 []
#eval exampleA 3 3 3 1 []
#eval exampleA 3 4 3 2 []
#eval exampleA 1 1 1 0 []
example:exampleA 2 2 0 2 []=none:=by native_decide
example:exampleA 2 2 1 2 []=none:=by native_decide
example:exampleA 2 2 2 2 []=some true:=by native_decide
example:exampleA 2 3 2 2 []=some false:=by native_decide
example:exampleA 2 3 8 2 []=some false:=by native_decide
example:exampleA 3 3 3 1 []=none:=by native_decide
example:exampleA 3 4 3 2 []=some false:=by native_decide
example:exampleA 1 1 1 0 []=none:=by native_decide

#print axioms horizon_state
#print axioms timeout_exact
#print axioms firstAt_exact_own_horizon
#print axioms cutEvent_exact
#print axioms timeout_trace_not_term
end ATG.PaperII.CanonicalDeadline1284
