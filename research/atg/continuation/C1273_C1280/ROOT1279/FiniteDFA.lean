import PaperIILoader

namespace ROOT1279
open PaperI.Native ATG.PaperII.Loader

def dest (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool) (s i : Nat) : Nat :=
  if i = 0 then 0 else if i = 3 then (if accept s then q else q+1) else delta s (i=2)

def row (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool) (s i : Nat) : Row :=
  ⟨dest q delta accept s i,[0,0,0,0,0,2,1,1,1,1,1]⟩

def code (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool) : Code :=
  ⟨q,(List.range (q*972)).map (fun j => row q delta accept (j/972) ((j%972)/243))⟩

theorem legal (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool)
    (hq : 0<q) (hd : ∀ s<q, ∀ b, delta s b<q) :
    Legal .decision (code q delta accept) := by
  refine ⟨hq,?_,?_⟩
  · simp [code,decision_scans]
  · intro r hr
    simp only [code,List.mem_map,List.mem_range] at hr
    obtain ⟨j,hj,rfl⟩:=hr
    apply (rowOK_iff _ _ _).mpr
    have hs : j/972<q := by omega
    refine ⟨?_,rfl,?_⟩
    · unfold row dest code
      simp
      split
      · omega
      · split
        · split <;> omega
        · have h:=hd (j/972) hs (decide ((j%972)/243=2))
          omega
    · simp [row]

def cfg (s h T : Nat) : Config :=
  ⟨s,h,List.replicate 5 0,List.replicate 5 (List.replicate (T+1) 0),[]⟩

theorem row_exact (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool)
    (s i : Nat) (hs : s<q) (hi : i<4) :
    (code q delta accept).rows.getD (rowIndex .decision s i [0,0,0,0,0])
      (defaultRow q) = row q delta accept s i := by
  have hb : s*972+i*243<q*972 := by omega
  have hdiv : (s*972+i*243)/972=s := by omega
  have hmod : (s*972+i*243)%972/243=i := by omega
  have hm : (i*243)%972/243=i := by omega
  simp [code,rowIndex,decision_scans,scanCode,List.getD_eq_getElem?_getD,hb,hdiv,hm,Nat.mul_comm,Nat.mul_left_comm]

theorem step_exact (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool)
    (F : Bits) (s h T : Nat) (hs : s<q) :
    step .decision (some (code q delta accept)) F (cfg s h T) =
      cfg (dest q delta accept s (inputSymbol F h)) (min (F.length+1) (h+1)) T := by
  have hx : scannedWork .decision (cfg s h T)=[0,0,0,0,0] := by
    simp [scannedWork,cfg,tapes,List.range,List.range.loop]
  have hr := row_exact q delta accept s (inputSymbol F h) hs (inputSymbol_bound F h)
  change (if s<q then applyRow .decision F (cfg s h T) (actualRule .decision (code q delta accept) F (cfg s h T)) else cfg s h T) = _
  rw [if_pos hs]
  change applyRow .decision F (cfg s h T) (actualRule .decision (code q delta accept) F (cfg s h T)) = _
  unfold actualRule
  rw [hx]
  change applyRow .decision F (cfg s h T) ((code q delta accept).rows.getD (rowIndex .decision s (inputSymbol F h) [0,0,0,0,0]) (defaultRow q)) = _
  rw [hr]
  simp [applyRow,cfg,row,tapes,List.range,List.range.loop,moveInput,moveHead,appendAction]


-- Same chronological iterator convention as E1276 and pinned FairProducer.
def run (f : Config → Config) (c : Config) : Nat → Config
  | 0 => c
  | j+1 => f (run f c j)

theorem run_eq (f : Config → Config) (c : Config) (n : Nat) :
    run f (f c) n = f (run f c n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run,ih]

theorem run_chain (f : Config → Config) (c : Config) (n : Nat) :
    run f c n = (makeChain f c n).getD n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [run,←run_eq f c n,ih]
    change (makeChain f (f c) n).getD n (f c) = (makeChain f (f c) n).getD n c
    rw [makeChain_getD_at _ _ c _ _ (Nat.le_refl _)]

theorem fold_live (q : Nat) (delta : Nat → Bool → Nat)
    (hd : ∀ s<q, ∀ b, delta s b<q) (F : Bits) (s : Nat) (hs : s<q) :
    F.foldl delta s<q := by
  induction F generalizing s with
  | nil => exact hs
  | cons b F ih => exact ih _ (hd s hs b)

theorem origin (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool)
    (hq : 0<q) (T : Nat) :
    initial .decision (some (code q delta accept)) T = cfg 0 0 T := by
  have hn : (code q delta accept).rows.isEmpty=false := by
    simp [code]; omega
  simp [initial,hn,cfg,tapes]

theorem native_prefix (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool)
    (hq : 0<q) (hd : ∀ s<q, ∀ b, delta s b<q)
    (F : Bits) (T i : Nat) (hi : i≤F.length) :
    run (step .decision (some (code q delta accept)) F)
      (initial .decision (some (code q delta accept)) T) (i+1) =
      cfg ((F.take i).foldl delta 0) (i+1) T := by
  induction i with
  | zero =>
    rw [run,run,origin q delta accept hq,step_exact _ _ _ _ _ _ _ hq]
    simp [dest,inputSymbol,cfg]
  | succ i ih =>
    have hj : i<F.length := by omega
    rw [run,ih (by omega),step_exact _ _ _ _ _ _ _ (fold_live q delta hd (F.take i) 0 hq)]
    have hb : inputSymbol F (i+1)=bitNat F[i]+1 := by
      simp [inputSymbol,show i+1≤F.length by omega,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    rw [hb,List.take_succ_eq_append_getElem hj]
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    cases hx:F[i] <;> simp [dest,bitNat,Nat.min_eq_right (show i+1+1≤F.length+1 by omega),Nat.add_assoc]

theorem terminal (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool)
    (hq : 0<q) (hd : ∀ s<q, ∀ b, delta s b<q) (F : Bits) (T : Nat) :
    run (step .decision (some (code q delta accept)) F)
      (initial .decision (some (code q delta accept)) T) (F.length+2) =
      cfg (if accept (F.foldl delta 0) then q else q+1) (F.length+1) T := by
  rw [show F.length+2=F.length+1+1 by omega,run,native_prefix q delta accept hq hd F T F.length (by omega)]
  simp only [List.take_length]
  rw [step_exact _ _ _ _ _ _ _ (fold_live q delta hd F 0 hq)]
  have hsym : inputSymbol F (F.length+1)=3 := by
    simp [inputSymbol,show ¬F.length+1≤F.length by omega]
  simp [hsym,dest,Nat.min_eq_left (show F.length+1≤F.length+1+1 by omega)]

theorem earlier_live (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool)
    (hq : 0<q) (hd : ∀ s<q, ∀ b, delta s b<q) (F : Bits) (T j : Nat)
    (hj : j<F.length+2) :
    (run (step .decision (some (code q delta accept)) F)
      (initial .decision (some (code q delta accept)) T) j).state<q := by
  cases j with
  | zero => rw [run,origin q delta accept hq]; exact hq
  | succ j =>
    rw [native_prefix q delta accept hq hd F T j (by omega)]
    exact fold_live q delta hd (F.take j) 0 hq


theorem packed_terminal (q : Nat) (delta : Nat → Bool → Nat) (accept : Nat → Bool)
    (hq : 0<q) (hd : ∀ s<q, ∀ b, delta s b<q) (F : Bits) :
    ∃ Z z W vals,
      Term (code q delta accept) F 1 (F.length+2) Z vals ∧
      checkPackedTrace .decision (markedCode .decision (code q delta accept))
        (mark F) (F.length+2) z=true ∧
      checkPackedClock (F.length+2) (F.length+2) 1 W=true ∧
      (Z.getD (F.length+2) (initial .decision (some (code q delta accept)) (F.length+2))).state =
        if accept (F.foldl delta 0) then q else q+1 := by
  let C := code q delta accept
  let t := F.length+2
  let c := initial .decision (some C) t
  let Z := makeChain (step .decision (some C) F) c t
  have hp := serialize_exact .decision C (legal q delta accept hq hd)
  have hcheck : checkRows .decision (some C) F t Z=true :=
    (checkRows_exact _ _ _ _ _).mpr
      ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  let z := packTrace .decision C.q F.length t (rankRows C.q) (Z.map (encodeWire .decision C.q F.length t))
  have hz : checkPackedTrace .decision (markedCode .decision C) (mark F) t z=true :=
    checked_packed_roundtrip_valid hp hcheck
  have hlast : (Z.getD t c).state=if accept (F.foldl delta 0) then q else q+1 := by
    change ((makeChain (step .decision (some C) F) c t).getD t c).state=_
    rw [←run_chain]
    rw [terminal q delta accept hq hd F t]
    rfl
  have hlive : ∀ j<t,(Z.getD j c).state<C.q := by
    intro j hj
    change ((makeChain (step .decision (some C) F) c t).getD j c).state<q
    rw [makeChain_getD_at _ _ _ _ _ (Nat.le_of_lt hj),←run_chain]
    exact earlier_live q delta accept hq hd F t j hj
  have hfirst : firstTerminalRows .decision C F t Z :=
    ⟨(checkRows_exact _ _ _ _ _).mp hcheck,by dsimp [t]; omega,hlive,by
      rw [hlast]; change _ = q ∨ _ = q+1
      cases accept (F.foldl delta 0) <;> simp⟩
  have hc : t≤(F.length+2)^1 := by simp [t]
  obtain ⟨vals,hterm⟩ := (term_clock_exact C F 1 t Z).mpr ⟨by decide,hfirst,hc⟩
  obtain ⟨W,hW⟩ := packedClock_exists (by omega : 1≤F.length+2) (by dsimp [t]; omega : 1≤t) hc
  exact ⟨Z,z,W,vals,hterm,hz,hW,hlast⟩

#print axioms legal
#print axioms row_exact
#print axioms step_exact
#print axioms run_chain
#print axioms native_prefix
#print axioms terminal
#print axioms earlier_live
#print axioms packed_terminal

-- Actual finite native parity-DFA controls, including empty input.
def parityDelta (s : Nat) (b : Bool) : Nat := if b then 1-s else s
def parityAccept (s : Nat) : Bool := s=1
def parityCode := code 2 parityDelta parityAccept
def parityControl (F : Bits) (expected : Bool) : Bool :=
  let cs := makeChain (step .decision (some parityCode) F)
      (initial .decision (some parityCode) (F.length+2)) (F.length+2)
  let pre := (cs.take (F.length+2)).all (fun c => decide (c.state<2))
  pre && ((cs.getD (F.length+2) (initial .decision (some parityCode) (F.length+2))).state
    == if expected then 2 else 3)

#eval parityControl [] false
#eval parityControl [true] true
#eval parityControl [false,true,false,true] false
#eval parityControl [true,false,true,true] true
end ROOT1279
