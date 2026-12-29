import LocalTableau2445
import RowQuery
import LocalStackLaw

/-! Concrete relative-stack local rule indices. The fixed machine
determines the finite dispatch table. Only n+17 prior-row ports are
inspected by each bit, independent of tape width B or elapsed time.
State/head bits, prior output bit, two front cells, and one pop and
one push neighbor suffice. -/
namespace ATG.PaperII.TMLocal2445
open PNP.TM
open G2444 ATG.C2438
open ATG.PaperII.LocalTableau2445
noncomputable section

def fieldCount (n B : Nat) := n+6+8*B
def portCount (n : Nat) := n+17

def leftBase (n : Nat) := n+6
def rightBase (n B : Nat) := n+6+4*B

def inLeft (n B f : Nat) : Bool := decide (n+6 ≤ f ∧ f < rightBase n B)
def inRight (n B f : Nat) : Bool := decide (rightBase n B ≤ f)
def stackIndex (n B f : Nat) : Nat :=
  if inLeft n B f then (f-leftBase n)/4 else (f-rightBase n B)/4
def stackSymbol (n B f : Nat) : Nat :=
  if inLeft n B f then (f-leftBase n)%4 else (f-rightBase n B)%4

def localAddress (n B f j : Nat) : Nat :=
  if j < n+6 then j
  else if j = n+6 then f
  else if j < n+11 then leftBase n+(j-(n+7))
  else if j < n+15 then rightBase n B+(j-(n+11))
  else if j = n+15 then
    if (inLeft n B f || inRight n B f) && decide (stackIndex n B f+1 < B) then f+4 else 0
  else if (inLeft n B f || inRight n B f) && decide (0<stackIndex n B f) then f-4 else 0

theorem localAddress_bound (n B f j : Nat) (hB:0<B)
    (hf : f < fieldCount n B) (hj : j < portCount n) :
    localAddress n B f j < fieldCount n B := by
  unfold localAddress
  split
  · unfold fieldCount
    omega
  · split
    · exact hf
    · split
      · unfold leftBase fieldCount
        omega
      · split
        · unfold rightBase fieldCount
          omega
        · split
          · split
            · rename_i h
              have hh : (inLeft n B f=true ∨ inRight n B f=true) ∧ stackIndex n B f+1 < B := by
                simpa [Bool.and_eq_true,Bool.or_eq_true] using h
              rcases hh.1 with hl|hr
              · have hl' : n+6≤f ∧ f<n+6+4*B := by simpa [inLeft,rightBase] using hl
                unfold fieldCount
                omega
              · have hr' : n+6+4*B≤f := by simpa [inRight,rightBase] using hr
                have hs := hh.2
                have hNL : inLeft n B f=false := by simp [inLeft,rightBase];omega
                simp [stackIndex,hNL,rightBase] at hs
                unfold fieldCount at *
                omega
            · unfold fieldCount
              omega
          · split <;> unfold fieldCount at * <;> omega

def localPort {n B : Nat} (hB : 0<B) (f : Fin (fieldCount n B)) (j : Fin (portCount n)) :
    Fin (fieldCount n B) :=
  ⟨localAddress n B f.val j.val,localAddress_bound _ _ _ _ hB f.isLt j.isLt⟩

def getP {n : Nat} (b : Fin (portCount n)→Bool) (j : Nat) : Bool :=
  if h:j<portCount n then b ⟨j,h⟩ else false

def oldBit {n : Nat} (b : Fin (portCount n)→Bool) : Bool := getP b (n+6)
def popBit {n : Nat} (b : Fin (portCount n)→Bool) : Bool := getP b (n+15)
def pushBit {n : Nat} (b : Fin (portCount n)→Bool) : Bool := getP b (n+16)

def localAction {n B : Nat} (f : Fin (fieldCount n B)) (b : Fin (portCount n)→Bool)
    (tr : Transition n) : Bool :=
  if f.val<n+2 then decide (stateNum tr.nextState=f.val)
  else if f.val<n+6 then
    match tr.move with
    | .stay => decide (sym tr.write = f.val-(n+2))
    | .left => getP b (n+7+(f.val-(n+2)))
    | .right => getP b (n+11+(f.val-(n+2)))
  else
    let s:=stackSymbol n B f.val
    let i:=stackIndex n B f.val
    let pop:=if i+1<B then popBit b else decide (s=0)
    let push:=if i=0 then decide (s=sym tr.write) else pushBit b
    if inLeft n B f.val then
      match tr.move with
      | .stay=>oldBit b
      | .left=>pop
      | .right=>push
    else
      match tr.move with
      | .stay=>oldBit b
      | .left=>push
      | .right=>pop

def localBit {n B : Nat} (tm : TM n) (f : Fin (fieldCount n B))
    (b : Fin (portCount n)→Bool) : Bool :=
  if getP b n || getP b (n+1) then oldBit b
  else (List.finRange n).any (fun q=>
    ([Symbol.blank,.zero,.one,.mark] : List Symbol).any (fun s=>
      getP b q.val && getP b (n+2+sym s) && localAction f b (tm.transition q s)))

theorem chartOld {n B : Nat} (hB : 0<B) (f : Fin (fieldCount n B))
    (a : Fin (fieldCount n B)→Bool) :
    oldBit (fun j=>a (localPort hB f j))=a f := by
  unfold oldBit getP
  rw [dif_pos (by unfold portCount;omega)]
  dsimp only
  congr 1
  apply Fin.ext
  simp [localPort,localAddress]

/-- Every low global state/head port reads exactly its own field.
    This is independent of the physical tape width. -/
theorem lowPort_exact {n B : Nat} (hB : 0<B) (f : Fin (fieldCount n B))
    (a : Fin (fieldCount n B)→Bool) (j : Nat) (hj:j<n+6) :
    getP (fun k=>a (localPort hB f k)) j =
      a ⟨j,by unfold fieldCount;omega⟩ := by
  unfold getP
  rw [dif_pos (by unfold portCount;omega)]
  dsimp only
  congr 1
  apply Fin.ext
  simp [localPort,localAddress,hj]

theorem frontLeft_exact {n B : Nat} (hB : 0<B) (f : Fin (fieldCount n B))
    (a : Fin (fieldCount n B)→Bool) (s : Fin 4) :
    getP (fun k=>a (localPort hB f k)) (n+7+s.val) =
      a ⟨leftBase n+s.val,by have h:=s.isLt;unfold fieldCount leftBase;omega⟩ := by
  have hs := s.isLt
  unfold getP
  rw [dif_pos (by unfold portCount;omega)]
  dsimp only
  congr 1
  apply Fin.ext
  simp [localPort,localAddress,show ¬n+7+s.val<n+6 by omega,
    show n+7+s.val≠n+6 by omega,show n+7+s.val<n+11 by omega]

theorem frontRight_exact {n B : Nat} (hB : 0<B) (f : Fin (fieldCount n B))
    (a : Fin (fieldCount n B)→Bool) (s : Fin 4) :
    getP (fun k=>a (localPort hB f k)) (n+11+s.val) =
      a ⟨rightBase n B+s.val,by have h:=s.isLt;unfold fieldCount rightBase;omega⟩ := by
  have hs := s.isLt
  unfold getP
  rw [dif_pos (by unfold portCount;omega)]
  dsimp only
  congr 1
  apply Fin.ext
  simp [localPort,localAddress,show ¬n+11+s.val<n+6 by omega,
    show n+11+s.val≠n+6 by omega,show ¬n+11+s.val<n+11 by omega,
    show n+11+s.val<n+15 by omega]

theorem popPort_exact {n B : Nat} (hB : 0<B) (f : Fin (fieldCount n B))
    (a : Fin (fieldCount n B)→Bool)
    (hs : inLeft n B f.val=true ∨ inRight n B f.val=true)
    (hi : stackIndex n B f.val+1<B) :
    popBit (fun k=>a (localPort hB f k)) =
      a ⟨f.val+4,by
        have hh := localAddress_bound n B f.val (n+15) hB f.isLt (by unfold portCount;omega)
        simpa [localAddress,hs,hi] using hh⟩ := by
  unfold popBit getP
  rw [dif_pos (by unfold portCount;omega)]
  dsimp only
  congr 1
  apply Fin.ext
  simp [localPort,localAddress,hs,hi]

theorem pushPort_exact {n B : Nat} (hB : 0<B) (f : Fin (fieldCount n B))
    (a : Fin (fieldCount n B)→Bool)
    (hs : inLeft n B f.val=true ∨ inRight n B f.val=true)
    (hi : 0<stackIndex n B f.val) :
    pushBit (fun k=>a (localPort hB f k)) =
      a ⟨f.val-4,by have h:=f.isLt;omega⟩ := by
  unfold pushBit getP
  rw [dif_pos (by unfold portCount;omega)]
  dsimp only
  congr 1
  apply Fin.ext
  simp [localPort,localAddress,hs,hi]

def realRow {n B : Nat} (c : Config n) (f : Fin (fieldCount n B)) : Bool :=
  @decide (rowTruth B c f.val) (Classical.propDecidable _)

theorem stateQuery_exact {n B : Nat} (hB : 0<B) (f : Fin (fieldCount n B))
    (c : Config n) (j : Nat) (hj:j<n+2) :
    getP (fun k=>realRow c (localPort hB f k)) j = decide (stateNum c.state=j) := by
  rw [lowPort_exact hB f _ j (by omega)]
  simp [realRow,rowTruth,hj]

theorem headQuery_exact {n B : Nat} (hB : 0<B) (f : Fin (fieldCount n B))
    (c : Config n) (s : Symbol) :
    getP (fun k=>realRow c (localPort hB f k)) (n+2+sym s) =
      decide (c.tape.head=s) := by
  have hs:=sym_lt s
  rw [lowPort_exact hB f _ _ (by omega)]
  simp [realRow,rowTruth,show ¬n+2+sym s<n+2 by omega,
    show n+2+sym s<n+6 by omega,sym_inj.eq_iff]

theorem localBit_running {n B : Nat} (hB : 0<B) (tm : TM n) (f : Fin (fieldCount n B))
    (c : Config n) (q : Fin n) (hq:c.state=.running q) :
    localBit tm f (fun k=>realRow c (localPort hB f k)) =
      localAction f (fun k=>realRow c (localPort hB f k)) (tm.transition q c.tape.head) := by
  unfold localBit
  rw [stateQuery_exact hB f c n (by omega),stateQuery_exact hB f c (n+1) (by omega),hq]
  have hn : q.val≠n := by have h:=q.isLt;omega
  have hn' : q.val≠n+1 := by have h:=q.isLt;omega
  simp only [stateNum,hn,hn',decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q',hq',hh⟩
    obtain ⟨s,hs,he⟩ := List.any_eq_true.mp hh
    rw [stateQuery_exact hB f c q'.val (by have h:=q'.isLt;omega),
      headQuery_exact hB f c s,hq] at he
    simp only [stateNum,Bool.and_eq_true,decide_eq_true_eq] at he
    have hqq : q'=q := Fin.ext he.1.1.symm
    rw [hqq,←he.1.2] at he
    exact he.2
  · intro h
    refine ⟨q,List.mem_finRange q,List.any_eq_true.mpr ?_⟩
    refine ⟨c.tape.head,by cases c.tape.head <;> decide,?_⟩
    rw [stateQuery_exact hB f c q.val (by have hh:=q.isLt;omega),
      headQuery_exact hB f c c.tape.head,hq]
    simp [stateNum,h]

theorem localBit_halted {n B : Nat} (hB : 0<B) (tm : TM n) (f : Fin (fieldCount n B))
    (c : Config n) (s : HaltState) (hs:c.state=.halted s) :
    localBit tm f (fun k=>realRow c (localPort hB f k)) = realRow c f := by
  unfold localBit
  rw [stateQuery_exact hB f c n (by omega),stateQuery_exact hB f c (n+1) (by omega),hs]
  cases s <;> simp [stateNum,chartOld]

def leftAddr {n B : Nat} (i : Fin B) (s : Fin 4) : Fin (fieldCount n B) :=
  ⟨leftBase n+4*i.val+s.val,by have hi:=i.isLt;have hs:=s.isLt;unfold fieldCount leftBase;omega⟩
def rightAddr {n B : Nat} (i : Fin B) (s : Fin 4) : Fin (fieldCount n B) :=
  ⟨rightBase n B+4*i.val+s.val,by have hi:=i.isLt;have hs:=s.isLt;unfold fieldCount rightBase;omega⟩

theorem realRow_left {n B : Nat} (c : Config n) (i : Fin B) (s : Fin 4) :
    realRow c (leftAddr i s) = decide (sym (atSlot c.tape.left i.val)=s.val) := by
  have hi:=i.isLt;have hs:=s.isLt
  have h0 : ¬leftBase n+4*i.val+s.val<n+2 := by unfold leftBase;omega
  have h1 : ¬leftBase n+4*i.val+s.val<n+6 := by unfold leftBase;omega
  have h2 : leftBase n+4*i.val+s.val<n+6+4*B := by unfold leftBase;omega
  simp only [realRow,leftAddr,rowTruth,h0,h1,h2,if_false,if_true]
  have hsub : leftBase n+4*i.val+s.val-(n+6)=4*i.val+s.val := by unfold leftBase;omega
  rw [hsub,show (4*i.val+s.val)/4=i.val by omega,show (4*i.val+s.val)%4=s.val by omega]
  simp [atSlot]

theorem realRow_right {n B : Nat} (c : Config n) (i : Fin B) (s : Fin 4) :
    realRow c (rightAddr i s) = decide (sym (atSlot c.tape.right i.val)=s.val) := by
  have hi:=i.isLt;have hs:=s.isLt
  have h0 : ¬rightBase n B+4*i.val+s.val<n+2 := by unfold rightBase;omega
  have h1 : ¬rightBase n B+4*i.val+s.val<n+6 := by unfold rightBase;omega
  have h2 : ¬rightBase n B+4*i.val+s.val<n+6+4*B := by unfold rightBase;omega
  simp only [realRow,rightAddr,rowTruth,h0,h1,h2,if_false]
  have hsub : rightBase n B+4*i.val+s.val-(n+6+4*B)=4*i.val+s.val := by unfold rightBase;omega
  rw [hsub,show (4*i.val+s.val)/4=i.val by omega,show (4*i.val+s.val)%4=s.val by omega]
  simp [atSlot]

theorem leftAddr_fields {n B : Nat} (i : Fin B) (s : Fin 4) :
    inLeft n B (leftAddr (n:=n) i s).val=true ∧
    stackIndex n B (leftAddr (n:=n) i s).val=i.val ∧
    stackSymbol n B (leftAddr (n:=n) i s).val=s.val := by
  have hi:=i.isLt;have hs:=s.isLt
  have hl : inLeft n B (leftAddr (n:=n) i s).val=true := by
    simp [inLeft,leftAddr,leftBase,rightBase];omega
  refine ⟨hl,?_,?_⟩
  · unfold stackIndex; rw [if_pos hl]; simp [leftAddr,leftBase];omega
  · unfold stackSymbol; rw [if_pos hl]; simp [leftAddr,leftBase];omega

theorem rightAddr_fields {n B : Nat} (i : Fin B) (s : Fin 4) :
    inLeft n B (rightAddr (n:=n) i s).val=false ∧
    inRight n B (rightAddr (n:=n) i s).val=true ∧
    stackIndex n B (rightAddr (n:=n) i s).val=i.val ∧
    stackSymbol n B (rightAddr (n:=n) i s).val=s.val := by
  have hi:=i.isLt;have hs:=s.isLt
  have hl : inLeft n B (rightAddr (n:=n) i s).val=false := by
    simp [inLeft,rightAddr,rightBase];omega
  have hr : inRight n B (rightAddr (n:=n) i s).val=true := by
    simp [inRight,rightAddr,rightBase];omega
  refine ⟨hl,hr,?_,?_⟩
  · unfold stackIndex; rw [if_neg (by simp [hl])]; simp [rightAddr,rightBase];omega
  · unfold stackSymbol; rw [if_neg (by simp [hl])]; simp [rightAddr,rightBase];omega

def moved {n : Nat} (c : Config n) (tr : Transition n) : Config n :=
  ⟨tr.nextState,applyMove (c.tape.write tr.write) tr.move⟩

theorem localAction_state {n B : Nat} (hB:0<B) (c : Config n)
    (tr : Transition n) (f : Fin (fieldCount n B)) (hf:f.val<n+2) :
    localAction f (fun k=>realRow c (localPort hB f k)) tr =
      realRow (moved c tr) f := by
  simp [localAction,hf,realRow,rowTruth,moved]

theorem localAction_head {n B : Nat} (hB:0<B) (c : Config n)
    (tr : Transition n) (s : Fin 4) :
    let f : Fin (fieldCount n B) := ⟨n+2+s.val,by have hs:=s.isLt;unfold fieldCount;omega⟩
    localAction f (fun k=>realRow c (localPort hB f k)) tr =
      realRow (moved c tr) f := by
  dsimp only
  let f : Fin (fieldCount n B) := ⟨n+2+s.val,by have hs:=s.isLt;unfold fieldCount;omega⟩
  change localAction f (fun k=>realRow c (localPort hB f k)) tr=realRow (moved c tr) f
  have hs:=s.isLt
  have h0 : ¬f.val<n+2 := by simp [f]
  have h1 : f.val<n+6 := by simp [f];omega
  have hn : f.val-(n+2)=s.val := by simp [f]
  unfold localAction
  rw [if_neg h0,if_pos h1,hn]
  have he : realRow (moved c tr) f=decide (sym (moved c tr).tape.head=s.val) := by
    simp [realRow,rowTruth,h0,h1,hn]
  rw [he]
  cases h : tr.move
  · have hfront := frontLeft_exact hB f (realRow c) s
    have hh : (⟨leftBase n+s.val,by unfold fieldCount leftBase;omega⟩ : Fin (fieldCount n B)) =
        leftAddr ⟨0,hB⟩ s := Fin.ext (by simp [leftAddr])
    rw [hfront,hh,realRow_left]
    rw [show (moved c tr).tape.head=atSlot c.tape.left 0 by simpa [moved,h] using (left_move_fields c.tape tr.write 0).1]
  · have hfront := frontRight_exact hB f (realRow c) s
    have hh : (⟨rightBase n B+s.val,by unfold fieldCount rightBase;omega⟩ : Fin (fieldCount n B)) =
        rightAddr ⟨0,hB⟩ s := Fin.ext (by simp [rightAddr])
    rw [hfront,hh,realRow_right]
    rw [show (moved c tr).tape.head=atSlot c.tape.right 0 by simpa [moved,h] using (right_move_fields c.tape tr.write 0).1]
  · rw [show (moved c tr).tape.head=tr.write by simpa [moved,h] using (stay_fields c.tape tr.write 0).1]

theorem localAction_left {n B : Nat} (hB:0<B) (c : Config n)
    (tr : Transition n) (i : Fin B) (s : Fin 4)
    (hlen:c.tape.left.length≤B) :
    let f:=leftAddr (n:=n) i s
    localAction f (fun k=>realRow c (localPort hB f k)) tr =
      realRow (moved c tr) f := by
  dsimp only
  let f := leftAddr (n:=n) i s
  have ⟨hf,hi,hs⟩ := leftAddr_fields (n:=n) i s
  have h0 : ¬f.val<n+2 := by simp [f,leftAddr,leftBase];omega
  have h1 : ¬f.val<n+6 := by simp [f,leftAddr,leftBase];omega
  unfold localAction
  rw [if_neg h0,if_neg h1]
  simp only [f,hi,hs,hf,if_true]
  rw [realRow_left]
  cases ht:tr.move
  · have hMove := (left_move_fields c.tape tr.write i.val).2.1
    change (if i.val+1<B then popBit (fun k=>realRow c (localPort hB (leftAddr i s) k))
      else decide (s.val=0)) = _
    rw [show atSlot (moved c tr).tape.left i.val=atSlot c.tape.left (i.val+1) by simpa [moved,ht] using hMove]
    by_cases hNext : i.val+1<B
    · rw [if_pos hNext,popPort_exact hB _ _ (Or.inl hf) (by rw [hi];exact hNext)]
      have hAddr : (⟨(leftAddr (n:=n) i s).val+4,by
        have h:=localAddress_bound n B (leftAddr (n:=n) i s).val (n+15) hB (leftAddr i s).isLt (by unfold portCount;omega)
        simpa [localAddress,hf,hi,hNext] using h⟩ : Fin (fieldCount n B)) =
        leftAddr ⟨i.val+1,hNext⟩ s := by apply Fin.ext; simp [leftAddr];omega
      rw [hAddr,realRow_left]
    · rw [if_neg hNext,padded_slot_blank _ _ (by omega)]
      simp [sym,eq_comm]
  · have hMove := (right_move_fields c.tape tr.write i.val).2.1
    rw [show atSlot (moved c tr).tape.left i.val=(if i.val=0 then tr.write else atSlot c.tape.left (i.val-1)) by simpa [moved,ht] using hMove]
    by_cases hZero : i.val=0
    · simp [hZero,eq_comm]
    · simp only [hZero,if_false]
      rw [pushPort_exact hB _ _ (Or.inl hf) (by rw [hi];omega)]
      have hAddr : (⟨(leftAddr (n:=n) i s).val-4,by have h:=(leftAddr (n:=n) i s).isLt;omega⟩ : Fin (fieldCount n B)) =
        leftAddr ⟨i.val-1,by have h:=i.isLt;omega⟩ s := by
          apply Fin.ext; simp [leftAddr];omega
      rw [hAddr,realRow_left]
  · rw [chartOld,realRow_left]
    rw [show atSlot (moved c tr).tape.left i.val=atSlot c.tape.left i.val by simpa [moved,ht] using (stay_fields c.tape tr.write i.val).2.1]

theorem localAction_right {n B : Nat} (hB:0<B) (c : Config n)
    (tr : Transition n) (i : Fin B) (s : Fin 4)
    (hlen:c.tape.right.length≤B) :
    let f:=rightAddr (n:=n) i s
    localAction f (fun k=>realRow c (localPort hB f k)) tr =
      realRow (moved c tr) f := by
  dsimp only
  let f := rightAddr (n:=n) i s
  have ⟨hf,hr,hi,hs⟩ := rightAddr_fields (n:=n) i s
  have h0 : ¬f.val<n+2 := by simp [f,rightAddr,rightBase];omega
  have h1 : ¬f.val<n+6 := by simp [f,rightAddr,rightBase];omega
  unfold localAction
  rw [if_neg h0,if_neg h1]
  simp only [f,hi,hs,hf,Bool.false_eq_true,if_false]
  rw [realRow_right]
  cases ht:tr.move
  · have hMove := (left_move_fields c.tape tr.write i.val).2.2
    rw [show atSlot (moved c tr).tape.right i.val=(if i.val=0 then tr.write else atSlot c.tape.right (i.val-1)) by simpa [moved,ht] using hMove]
    by_cases hZero : i.val=0
    · simp [hZero,eq_comm]
    · simp only [hZero,if_false]
      rw [pushPort_exact hB _ _ (Or.inr hr) (by rw [hi];omega)]
      have hAddr : (⟨(rightAddr (n:=n) i s).val-4,by have h:=(rightAddr (n:=n) i s).isLt;omega⟩ : Fin (fieldCount n B)) =
        rightAddr ⟨i.val-1,by have h:=i.isLt;omega⟩ s := by
          apply Fin.ext; simp [rightAddr];omega
      rw [hAddr,realRow_right]
  · have hMove := (right_move_fields c.tape tr.write i.val).2.2
    rw [show atSlot (moved c tr).tape.right i.val=atSlot c.tape.right (i.val+1) by simpa [moved,ht] using hMove]
    by_cases hNext : i.val+1<B
    · rw [if_pos hNext,popPort_exact hB _ _ (Or.inr hr) (by rw [hi];exact hNext)]
      have hAddr : (⟨(rightAddr (n:=n) i s).val+4,by
        have h:=localAddress_bound n B (rightAddr (n:=n) i s).val (n+15) hB (rightAddr i s).isLt (by unfold portCount;omega)
        simpa [localAddress,hf,hr,hi,hNext] using h⟩ : Fin (fieldCount n B)) =
        rightAddr ⟨i.val+1,hNext⟩ s := by apply Fin.ext; simp [rightAddr];omega
      rw [hAddr,realRow_right]
    · rw [if_neg hNext,padded_slot_blank _ _ (by omega)]
      simp [sym,eq_comm]
  · rw [chartOld,realRow_right]
    rw [show atSlot (moved c tr).tape.right i.val=atSlot c.tape.right i.val by simpa [moved,ht] using (stay_fields c.tape tr.write i.val).2.2]

/-- Exact one-step local rule for EVERY field of an actual padded
    physical TM configuration. No hypothesis of a local circuit evaluator:
    the finite truth bit was constructed explicitly above from actual
    transition data and finitely many previous-row ports. -/
theorem localStep_exact {n B : Nat} (hB : 0<B) (tm : TM n) (c : Config n)
    (f : Fin (fieldCount n B))
    (hL : c.tape.left.length≤B) (hR : c.tape.right.length≤B) :
    localBit tm f (fun j=>realRow c (localPort hB f j)) = realRow (step tm c) f := by
  cases hq:c.state with
  | halted s =>
    rw [localBit_halted hB tm f c s hq]
    simp [step,hq]
  | running q =>
    rw [localBit_running hB tm f c q hq]
    have he : step tm c = moved c (tm.transition q c.tape.head) := by
      simp [step,hq,moved,Tape.read]
    rw [he]
    by_cases hstate : f.val<n+2
    · exact localAction_state hB c _ f hstate
    · by_cases hhead : f.val<n+6
      · let s : Fin 4 := ⟨f.val-(n+2),by omega⟩
        have hf : f = (⟨n+2+s.val,by have hs:=s.isLt;unfold fieldCount;omega⟩ : Fin (fieldCount n B)) :=
          Fin.ext (by simp [s];omega)
        rw [hf]
        exact localAction_head hB c _ s
      · by_cases hleft : f.val<rightBase n B
        · let i : Fin B := ⟨(f.val-leftBase n)/4,by unfold leftBase rightBase at *;omega⟩
          let s : Fin 4 := ⟨(f.val-leftBase n)%4,Nat.mod_lt _ (by decide)⟩
          have hf : f = leftAddr i s := Fin.ext (by
            simp only [leftAddr,i,s,leftBase]
            omega)
          rw [hf]
          exact localAction_left hB c _ i s hL
        · have hfB:=f.isLt
          let i : Fin B := ⟨(f.val-rightBase n B)/4,by unfold rightBase fieldCount at *;omega⟩
          let s : Fin 4 := ⟨(f.val-rightBase n B)%4,Nat.mod_lt _ (by decide)⟩
          have hf : f = rightAddr i s := Fin.ext (by
            simp only [rightAddr,i,s,rightBase]
            unfold rightBase at hleft
            omega)
          rw [hf]
          exact localAction_right hB c _ i s hR

#print axioms localStep_exact
#print axioms localAction_left
#print axioms localAction_right
#print axioms localAction_state
#print axioms localAction_head
#print axioms realRow_left
#print axioms realRow_right
#print axioms leftAddr_fields
#print axioms rightAddr_fields
#print axioms stateQuery_exact
#print axioms headQuery_exact
#print axioms localBit_running
#print axioms localBit_halted
#print axioms frontLeft_exact
#print axioms frontRight_exact
#print axioms popPort_exact
#print axioms pushPort_exact
#print axioms localAddress_bound
#print axioms chartOld
#print axioms lowPort_exact
end
end ATG.PaperII.TMLocal2445
