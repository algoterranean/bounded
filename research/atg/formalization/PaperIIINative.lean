import PaperIIITrace

namespace ATGPaperIIINative
set_option maxRecDepth 2048
set_option maxHeartbeats 5000000
open ATGPaperIIITrace

inductive Sym where | blank | zero | one
  deriving DecidableEq, Repr
inductive Input where | left | zero | one | right
  deriving DecidableEq, Repr
inductive Move where | stay | left | right
  deriving DecidableEq, Repr
inductive Output where | none | zero | one
  deriving DecidableEq, Repr

def Sym.bit : Sym → Bool
  | .one => true
  | _ => false
def sym (b : Bool) : Sym := if b then .one else .zero
theorem sym_bit (b : Bool) : (sym b).bit = b := by cases b <;> decide

def move (m : Move) (n : Nat) : Nat :=
  match m with | .stay => n | .left => n-1 | .right => n+1

def commandCode : Command → Nat
  | .load false => 0 | .load true => 1
  | .backS => 2
  | .beginGate false => 3 | .beginGate true => 4
  | .read false => 5 | .read true => 6
  | .put => 7 | .backD => 8 | .swap => 9

def decode : Nat → Option Command
  | 0 => some (.load false) | 1 => some (.load true)
  | 2 => some .backS
  | 3 => some (.beginGate false) | 4 => some (.beginGate true)
  | 5 => some (.read false) | 6 => some (.read true)
  | 7 => some .put | 8 => some .backD | 9 => some .swap
  | _ => none

theorem code_bound (c : Command) : commandCode c<10 := by
  cases c <;> first | decide | (rename_i b; cases b <;> decide)

theorem decode_encode (c : Command) : decode (commandCode c)=some c := by
  cases c <;> first | rfl | (rename_i b; cases b <;> rfl)

structure Control where
  phase : Fin 96
  buffer : Fin 16
  swapped : Bool
  mode : Bool
  acc : Bool
  deriving DecidableEq, Repr

inductive Dest where
  | live (c : Control) | accept | reject
  deriving DecidableEq, Repr

structure Row where
  next : Dest
  wa : Sym
  wb : Sym
  ma : Move
  mb : Move
  mi : Move
  out : Output
  deriving DecidableEq, Repr

def idle (c : Control) (a b : Sym) : Row :=
  ⟨.live c,a,b,.stay,.stay,.right,.none⟩

def srcSym (c : Control) (a b : Sym) : Sym := if c.swapped then b else a

def commandRow (c : Control) (a b : Sym) : Option Command → Row
  | none => idle c a b
  | some (.load x) =>
    if c.swapped then {idle c a b with wb := sym x, mb := .right}
    else {idle c a b with wa := sym x, ma := .right}
  | some .backS =>
    if c.swapped then {idle c a b with mb := .left}
    else {idle c a b with ma := .left}
  | some (.beginGate x) =>
    idle {c with mode := x,acc := x} a b
  | some (.read x) =>
    let c' := {c with acc := if x then foldBit c.mode c.acc (srcSym c a b).bit else c.acc}
    if c.swapped then {idle c' a b with mb := .right}
    else {idle c' a b with ma := .right}
  | some .put =>
    if c.swapped then {idle c a b with wa := sym c.acc, ma := .right}
    else {idle c a b with wb := sym c.acc, mb := .right}
  | some .backD =>
    if c.swapped then {idle c a b with ma := .left}
    else {idle c a b with mb := .left}
  | some .swap => idle {c with swapped := !c.swapped} a b

def bufferNext (phase : Fin 96) (buffer : Fin 16) (bit : Bool) : Fin 16 :=
  if phase.val%24=5 then ⟨(2*buffer.val+bitNat bit)%16, Nat.mod_lt _ (by decide)⟩ else buffer

def dataRow (c : Control) (bit : Bool) (a b : Sym) : Row :=
  let z := bufferNext c.phase c.buffer bit
  if h : c.phase.val+1<96 then
    idle {c with phase := ⟨c.phase.val+1,h⟩, buffer := z} a b
  else commandRow {c with phase:=0,buffer:=0} a b (decode z.val)

def table (c : Control) (i : Input) (a b : Sym) : Row :=
  match i with
  | .left => idle c a b
  | .right => ⟨.accept,a,b,.stay,.stay,.stay,.one⟩
  | .zero => dataRow c false a b
  | .one => dataRow c true a b

def codeBits (n : Nat) : List Bool :=
  [n/8%2=1,n/4%2=1,n/2%2=1,n%2=1]
def word (x : Command) : List Bool :=
  (codeBits (commandCode x)).flatMap fun b => if b then clause1 else clause0

theorem word_length (c : Command) : (word c).length=96 := by
  cases c <;> first | decide | (rename_i b; cases b <;> decide)

def decoderStep (p : Fin 96 × Fin 16) (bit : Bool) : Fin 96 × Fin 16 :=
  (⟨(p.1.val+1)%96,Nat.mod_lt _ (by decide)⟩,bufferNext p.1 p.2 bit)

def decodeRun (L : List Bool) : Fin 96 × Fin 16 :=
  L.foldl decoderStep (0,0)

theorem decoder_word (c : Command) :
    decodeRun (word c) = (0,⟨commandCode c, Nat.lt_trans (code_bound c) (by decide)⟩) := by
  cases c <;> first | decide | (rename_i b; cases b <;> decide)

structure Physical where
  a : Nat → Sym
  b : Nat → Sym
  ah : Nat
  bh : Nat
  ih : Nat
  control : Control

def writeSym (t : Nat→Sym) (p : Nat) (b : Sym) : Nat→Sym :=
  fun j => if j=p then b else t j

theorem write_same (t : Nat→Sym) (p : Nat) : writeSym t p (t p)=t := by
  funext j
  by_cases h : j=p
  · subst j; simp [writeSym]
  · simp [writeSym,h]

theorem write_bit (t : Nat→Sym) (p : Nat) (b : Bool) :
    (fun j => (writeSym t p (sym b) j).bit)=writeBit (fun j => (t j).bit) p b := by
  funext j
  by_cases h : j=p
  · subst j; simp [writeSym,writeBit,sym_bit]
  · simp [writeSym,writeBit,h]

def applyLive (s : Physical) (r : Row) (c : Control) : Physical :=
  { a := writeSym s.a s.ah r.wa, b := writeSym s.b s.bh r.wb
    ah:=move r.ma s.ah,bh:=move r.mb s.bh,ih:=move r.mi s.ih,control:=c }

def applyRow (s : Physical) (r : Row) : Physical :=
  match r.next with
  | .live c => applyLive s r c
  | _ => s

def project (s : Physical) : WorkState :=
  if s.control.swapped then
    ⟨fun j => (s.b j).bit,fun j => (s.a j).bit,s.bh,s.ah,s.control.mode,s.control.acc⟩
  else
    ⟨fun j => (s.a j).bit,fun j => (s.b j).bit,s.ah,s.bh,s.control.mode,s.control.acc⟩

theorem command_physical (s : Physical) (x : Command) :
    project (applyRow s (commandRow s.control (s.a s.ah) (s.b s.bh) (some x))) =
      action (project s) x := by
  cases h : s.control.swapped <;> cases x <;>
    simp [commandRow,project,applyRow,applyLive,idle,action,h,srcSym,
      move,write_same,write_bit]

def bitInput (b : Bool) : Input := if b then .one else .zero

def scan (s : Physical) (bit : Bool) : Physical :=
  applyRow s (table s.control (bitInput bit) (s.a s.ah) (s.b s.bh))

def run (s : Physical) : List Bool → Physical
  | [] => s
  | b::bs => run (scan s b) bs

def scanCtrl (s : Physical) : Fin 96 × Fin 16 := (s.control.phase,s.control.buffer)

def withDecoder (s : Physical) (p : Fin 96 × Fin 16) (n : Nat) : Physical :=
  {s with ih := s.ih+n, control := {s.control with phase:=p.1,buffer:=p.2}}

theorem scan_nonfinal (s : Physical) (b : Bool) (h : s.control.phase.val+1<96) :
    scan s b=withDecoder s (decoderStep (scanCtrl s) b) 1 := by
  cases b <;> simp [scan,bitInput,table,dataRow,h,applyRow,applyLive,
    idle,move,write_same,withDecoder,decoderStep,scanCtrl,Nat.mod_eq_of_lt h]

theorem run_append (s : Physical) (L K : List Bool) :
    run s (L++K)=run (run s L) K := by
  induction L generalizing s with
  | nil => rfl
  | cons b bs ih => simp [run,ih]

theorem prefix_physical (s : Physical) (L : List Bool)
    (h : s.control.phase.val+L.length<96) :
    run s L = withDecoder s (L.foldl decoderStep (scanCtrl s)) L.length := by
  induction L generalizing s with
  | nil => simp [run,scanCtrl,withDecoder]
  | cons b bs ih =>
    have hn : s.control.phase.val+1<96 := by simp at h; omega
    have hs := scan_nonfinal s b hn
    have hp : (scan s b).control.phase.val=s.control.phase.val+1 := by
      rw [hs]; simp [withDecoder,scanCtrl,decoderStep,Nat.mod_eq_of_lt hn]
    have hh : (scan s b).control.phase.val+bs.length<96 := by
      rw [hp]; simp at h; omega
    rw [run,ih _ hh,hs]
    simp [withDecoder,scanCtrl,List.foldl_cons,Nat.add_left_comm,Nat.add_comm]

theorem proj_withDecoder (s : Physical) (p : Fin 96 × Fin 16) (n : Nat) :
    project (withDecoder s p n)=project s := by
  rfl

theorem final_scan (s : Physical) (b : Bool) (h : s.control.phase.val=95)
    (x : Command) (hx : decode (bufferNext s.control.phase s.control.buffer b).val=some x) :
    project (scan s b)=action (project s) x := by
  have hn : ¬s.control.phase.val+1<96 := by omega
  cases b <;> simp [scan,bitInput,table,dataRow,hn,hx]
  all_goals
    cases hb : s.control.swapped <;> cases x <;>
      simp [commandRow,project,applyRow,applyLive,idle,action,hb,srcSym,
        move,write_same,write_bit]

def preword (x : Command) : List Bool := (word x).take 95

theorem word_split (x : Command) : word x=preword x++[true] := by
  cases x <;> first | decide | (rename_i b; cases b <;> decide)

theorem preword_length (x : Command) : (preword x).length=95 := by
  simp [preword,word_length]

theorem preword_decode (x : Command) :
    decodeRun (preword x)=(95,⟨commandCode x,Nat.lt_trans (code_bound x) (by decide)⟩) := by
  cases x <;> first | decide | (rename_i b; cases b <;> decide)

theorem final_fields (s : Physical) (b : Bool) (h : s.control.phase.val=95)
    (x : Command) (hx : decode (bufferNext s.control.phase s.control.buffer b).val=some x) :
    let t := scan s b
    t.control.phase=0 ∧ t.control.buffer=0 ∧ t.ih=s.ih+1 := by
  have hn : ¬s.control.phase.val+1<96 := by omega
  cases b <;> simp [scan,bitInput,table,dataRow,hn,hx]
  all_goals
    cases hb : s.control.swapped <;> cases x <;>
      simp [commandRow,applyRow,applyLive,idle,move]

/-- Actual physical tape and head run through all ninety-six input bits. -/
theorem physical_word (s : Physical) (x : Command)
    (hp : s.control.phase=0) (hb : s.control.buffer=0) :
    let t := run s (word x)
    project t=action (project s) x ∧
      t.control.phase=0 ∧ t.control.buffer=0 ∧ t.ih=s.ih+96 := by
  let t := run s (preword x)
  have hlen : s.control.phase.val+(preword x).length<96 := by rw [hp,preword_length]; decide
  have H := prefix_physical s (preword x) hlen
  have H' : t=withDecoder s (decodeRun (preword x)) 95 := by
    simpa [t,scanCtrl,hp,hb,preword_length,decodeRun] using H
  have ht : t.control.phase.val=95 := by rw [H',preword_decode]; rfl
  have hx : decode (bufferNext t.control.phase t.control.buffer true).val=some x := by
    rw [H',preword_decode]
    change decode (bufferNext 95 ⟨commandCode x,_⟩ true).val=some x
    simpa [bufferNext] using decode_encode x
  have hproj : project t=project s := by rw [H',proj_withDecoder]
  have hhead : t.ih=s.ih+95 := by rw [H']; rfl
  rw [word_split,run_append]
  change project (scan t true)=action (project s) x ∧ _
  refine ⟨?_,?_⟩
  · rw [final_scan t true ht x hx,hproj]
  · have hh := final_fields t true ht x hx
    simpa [hhead,Nat.add_assoc] using hh

def rawStream (L : List Command) : List Bool := L.flatMap word

theorem rawStream_length (L : List Command) : (rawStream L).length=96*L.length := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
    simp [rawStream] at ih ⊢
    rw [word_length,ih,Nat.mul_succ,Nat.add_comm]

theorem physical_stream (s : Physical) (L : List Command)
    (hp : s.control.phase=0) (hb : s.control.buffer=0) :
    let t := run s (rawStream L)
    project t=execute (project s) L ∧
      t.control.phase=0 ∧ t.control.buffer=0 ∧ t.ih=s.ih+96*L.length := by
  induction L generalizing s with
  | nil => simpa [rawStream,run,execute] using And.intro hp hb
  | cons c cs ih =>
    let t := run s (word c)
    have h := physical_word s c hp hb
    have h' := ih t h.2.1 h.2.2.1
    have hr : rawStream (c::cs)=word c++rawStream cs := rfl
    dsimp
    rw [hr,run_append]
    change project (run t (rawStream cs))=execute (project s) (c::cs) ∧ _
    rw [execute,← h.1]
    exact ⟨h'.1,h'.2.1,h'.2.2.1,by rw [h'.2.2.2,h.2.2.2]; simp [Nat.mul_succ]; omega⟩

/- All encoded live control states, including unused states; every live state
   has exactly 36 scan triples (4 input symbols and 3 symbols on each tape). -/
def q : Nat := 96*16*8

def ctrlNum (c : Control) : Nat :=
  c.phase.val*128+c.buffer.val*8+
    bitNat c.swapped*4+bitNat c.mode*2+bitNat c.acc

theorem ctrlNum_bound (c : Control) : ctrlNum c<q := by
  have h1 := c.phase.isLt
  have h2 := c.buffer.isLt
  have h3 := bitNat_le c.swapped
  have h4 := bitNat_le c.mode
  have h5 := bitNat_le c.acc
  unfold ctrlNum q
  omega

def ctrlDecode (n : Fin q) : Control :=
  ⟨⟨n.val/128,by have h := n.isLt; unfold q at h; omega⟩,
    ⟨n.val/8%16,Nat.mod_lt _ (by decide)⟩,
    n.val/4%2=1,n.val/2%2=1,n.val%2=1⟩

theorem ctrlNum_decode (n : Fin q) : ctrlNum (ctrlDecode n)=n.val := by
  have h := n.isLt
  unfold ctrlNum ctrlDecode q at *
  simp only [bitNat,decide_eq_true_eq]
  split <;> split <;> split <;> omega

theorem ctrlDecode_num (c : Control) :
    ctrlDecode ⟨ctrlNum c,ctrlNum_bound c⟩=c := by
  cases c with
  | mk ph buf sw mo ac =>
    have hp := ph.isLt
    have hb := buf.isLt
    cases sw <;> cases mo <;> cases ac <;>
      simp [ctrlDecode,ctrlNum,bitNat,Fin.ext_iff] <;> omega

def symNum : Sym → Nat
  | .blank=>0 | .zero=>1 | .one=>2
def inputNum : Input → Nat
  | .left=>0 | .zero=>1 | .one=>2 | .right=>3

def symDecode (n : Nat) : Sym := if n=0 then .blank else if n=1 then .zero else .one
def inputDecode (n : Nat) : Input :=
  if n=0 then .left else if n=1 then .zero else if n=2 then .one else .right

theorem symNum_bound (x : Sym) : symNum x<3 := by cases x <;> decide
theorem inputNum_bound (x : Input) : inputNum x<4 := by cases x <;> decide
theorem symDecode_num (x : Sym) : symDecode (symNum x)=x := by cases x <;> rfl
theorem inputDecode_num (x : Input) : inputDecode (inputNum x)=x := by cases x <;> rfl

theorem symNum_decode (n : Nat) (h : n<3) : symNum (symDecode n)=n := by
  have hh : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases hh with hh|hh|hh <;> subst n <;> decide

theorem inputNum_decode (n : Nat) (h : n<4) : inputNum (inputDecode n)=n := by
  have hh : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases hh with hh|hh|hh|hh <;> subst n <;> decide

def rowNum (c : Control) (i : Input) (a b : Sym) : Nat :=
  36*ctrlNum c+9*inputNum i+3*symNum a+symNum b

theorem rowNum_bound (c : Control) (i : Input) (a b : Sym) : rowNum c i a b<36*q := by
  have hc := ctrlNum_bound c
  have hi := inputNum_bound i
  have ha := symNum_bound a
  have hb := symNum_bound b
  unfold rowNum
  omega

def rowAt (n : Fin (36*q)) : Row :=
  table (ctrlDecode ⟨n.val/36,by have h := n.isLt; omega⟩)
    (inputDecode (n.val/9%4)) (symDecode (n.val/3%3)) (symDecode (n.val%3))

theorem rowAt_num (c : Control) (i : Input) (a b : Sym) :
    rowAt ⟨rowNum c i a b,rowNum_bound c i a b⟩=table c i a b := by
  have hi := inputNum_bound i
  have ha := symNum_bound a
  have hb := symNum_bound b
  have h1 : rowNum c i a b/36=ctrlNum c := by unfold rowNum; omega
  have h2 : rowNum c i a b/9%4=inputNum i := by unfold rowNum; omega
  have h3 : rowNum c i a b/3%3=symNum a := by unfold rowNum; omega
  have h4 : rowNum c i a b%3=symNum b := by unfold rowNum; omega
  simp [rowAt,h1,h2,h3,h4,ctrlDecode_num,inputDecode_num,symDecode_num]

def destNum : Dest → Nat
  | .live c => ctrlNum c | .accept => q | .reject => q+1

theorem destNum_bound (d : Dest) : destNum d<q+2 := by
  cases d with
  | live c => have h := ctrlNum_bound c; simp [destNum]; omega
  | accept => simp [destNum]
  | reject => simp [destNum]

def moveNum : Move → Nat
  | .stay=>1 | .left=>0 | .right=>2
def outNum : Output → Nat
  | .none=>0 | .zero=>1 | .one=>2

def digits : Nat → Nat → List Bool
  | 0,_ => []
  | w+1,n => (n / 2^w % 2 = 1)::digits w n

def rowBits (r : Row) : List Bool :=
  digits 14 (destNum r.next) ++
  digits 2 (symNum r.wa) ++ digits 2 (symNum r.wb) ++
  digits 2 (moveNum r.mi) ++ digits 2 (moveNum r.ma) ++ digits 2 (moveNum r.mb) ++
  digits 2 (outNum r.out)

theorem digits_length (n w : Nat) : (digits w n).length=w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [digits,ih]

def digitValue : List Bool → Nat
  | []=>0
  | b::bs=>bitNat b*2^bs.length+digitValue bs

theorem digitValue_digits (n w : Nat) : digitValue (digits w n)=n%2^w := by
  induction w with
  | zero => simp [digits,digitValue,Nat.mod_one]
  | succ w ih =>
    simp only [digits,digitValue,digits_length,ih,Nat.pow_succ]
    have hbit : bitNat (decide (n/2^w%2=1))=n/2^w%2 := by
      have h : n/2^w%2<2 := Nat.mod_lt _ (by decide)
      by_cases hh : n/2^w%2=1
      · simp [bitNat,hh]
      · simp [bitNat,hh]; omega
    rw [hbit]
    have h := Nat.mod_add_div (n%(2^w*2)) (2^w)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at h
    simpa [Nat.mul_comm,Nat.add_comm] using h

theorem digits_roundtrip {n w : Nat} (h : n<2^w) :
    digitValue (digits w n)=n := by rw [digitValue_digits,Nat.mod_eq_of_lt h]
theorem rowBits_length (r : Row) : (rowBits r).length=26 := by simp [rowBits,digits_length]

def legalRow (r : Row) : Prop :=
  destNum r.next<q+2 ∧ symNum r.wa<3 ∧ symNum r.wb<3 ∧
    moveNum r.mi<3 ∧ moveNum r.ma<3 ∧ moveNum r.mb<3 ∧ outNum r.out<3

theorem every_row_legal (r : Row) : legalRow r := by
  refine ⟨destNum_bound _,symNum_bound _,symNum_bound _,?_,?_,?_,?_⟩
  all_goals first | (cases r.mi <;> decide) | (cases r.ma <;> decide) |
    (cases r.mb <;> decide) | (cases r.out <;> decide)

def fieldValue (bits : List Bool) (offset width : Nat) : Nat :=
  digitValue ((bits.drop offset).take width)

theorem row_fields_roundtrip (r : Row) :
    fieldValue (rowBits r) 0 14=destNum r.next ∧
    fieldValue (rowBits r) 14 2=symNum r.wa ∧
    fieldValue (rowBits r) 16 2=symNum r.wb ∧
    fieldValue (rowBits r) 18 2=moveNum r.mi ∧
    fieldValue (rowBits r) 20 2=moveNum r.ma ∧
    fieldValue (rowBits r) 22 2=moveNum r.mb ∧
    fieldValue (rowBits r) 24 2=outNum r.out := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := every_row_legal r
  have h0' : destNum r.next<2^14 := by unfold q at h0; omega
  have h1' : symNum r.wa<2^2 := by omega
  have h2' : symNum r.wb<2^2 := by omega
  have h3' : moveNum r.mi<2^2 := by omega
  have h4' : moveNum r.ma<2^2 := by omega
  have h5' : moveNum r.mb<2^2 := by omega
  have h6' : outNum r.out<2^2 := by omega
  simp only [fieldValue,rowBits,List.drop_append,List.length_append,digits_length,
    List.take_append,List.drop_zero,Nat.reduceAdd,Nat.reduceSub,List.take_zero,
    List.append_nil,List.nil_append,List.drop_of_length_le,
    List.take_of_length_le,Nat.le_refl]
  all_goals
    simp [digits_roundtrip h0',digits_roundtrip h1',digits_roundtrip h2',
      digits_roundtrip h3',digits_roundtrip h4',digits_roundtrip h5',digits_roundtrip h6']

theorem actual_destination_width : 2^13 < q+2 ∧ q+2 ≤ 2^14 := by decide

def rowTable : List Row := List.ofFn rowAt
theorem rowTable_length : rowTable.length=36*q := by rw [rowTable,List.length_ofFn]

theorem rowTable_lookup (c : Control) (i : Input) (a b : Sym) :
    rowTable[rowNum c i a b]?=some (table c i a b) := by
  rw [rowTable,List.getElem?_ofFn,dif_pos (rowNum_bound c i a b),rowAt_num]

def rawTable : List Bool := List.replicate q true ++ [false] ++ rowTable.flatMap rowBits

theorem row_bits_total (L : List Row) : (L.flatMap rowBits).length=26*L.length := by
  induction L with
  | nil => rfl
  | cons r rs ih => simp [rowBits_length,ih,Nat.mul_succ,Nat.add_comm]

theorem rawTable_length : rawTable.length=q+1+36*q*(14+12) := by
  simp only [rawTable,List.length_append,List.length_replicate,List.length_cons,List.length_nil,row_bits_total,rowTable_length]
  rw [Nat.mul_comm 26 (36*q)]

theorem row_slice (L : List Row) (i : Nat) (h : i<L.length) :
    ((L.flatMap rowBits).drop (26*i)).take 26=rowBits L[i] := by
  induction L generalizing i with
  | nil => simp at h
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero,List.flatMap_cons,List.drop_zero,List.getElem_cons_zero]
      rw [← rowBits_length r,List.take_left]
    | succ i =>
      have hi : i<rs.length := by simpa using h
      simp only [List.flatMap_cons,List.getElem_cons_succ,Nat.mul_succ,List.drop_append,
        rowBits_length]
      have hsub : 26*i+26-26=26*i := by omega
      have ht : (rowBits r).length≤26*i+26 := by rw [rowBits_length]; omega
      rw [List.drop_of_length_le ht,List.nil_append,hsub,ih i hi]

theorem raw_lookup (c : Control) (i : Input) (a b : Sym) :
    (rawTable.drop (q+1+26*rowNum c i a b)).take 26=rowBits (table c i a b) := by
  have h : rowNum c i a b<rowTable.length := by rw [rowTable_length]; exact rowNum_bound c i a b
  have hg : rowTable[rowNum c i a b]=table c i a b := by
    have H := rowTable_lookup c i a b
    rw [List.getElem?_eq_getElem h] at H
    exact Option.some.inj H
  have hcut : (List.replicate q true++[false]).length=q+1 := by simp
  unfold rawTable
  rw [List.drop_append,hcut]
  rw [List.drop_of_length_le (by rw [hcut]; omega),List.nil_append]
  rw [show q+1+26*rowNum c i a b-(q+1)=26*rowNum c i a b by omega]
  rw [row_slice _ _ h,hg]

def initialControl : Control := ⟨0,0,false,false,false⟩
theorem initialControl_num : ctrlNum initialControl=0 := by decide

/-- Terminal correctness is explicit; an accepting row can emit a bit. -/
structure Configuration where
  physical : Physical
  status : Option Bool
  output : List Bool

def blankPhysical : Physical := ⟨fun _=>.blank,fun _=>.blank,0,0,0,initialControl⟩
def initial : Configuration := ⟨blankPhysical,none,[]⟩

def readInput (F : List Bool) (h : Nat) : Input :=
  if h=0 then .left else if h≤F.length then bitInput (F.getD (h-1) false) else .right

def outputAppend (out : List Bool) (a : Output) : List Bool :=
  match a with | .none=>out | .zero=>out++[false] | .one=>out++[true]

def update (F : List Bool) (s : Configuration) (r : Row) : Configuration :=
  let dest := match r.next with | .live c=>c | _=>s.physical.control
  let phys := applyLive s.physical r dest
  ⟨{phys with ih := min phys.ih (F.length+1)},
    (match r.next with | .live _=>none | .accept=>some true | .reject=>some false),
    outputAppend s.output r.out⟩

def nativeStep (F : List Bool) (s : Configuration) : Configuration :=
  match s.status with
  | some _ => s
  | none =>
    let c := s.physical
    let i := readInput F c.ih
    let a := c.a c.ah
    let b := c.b c.bh
    update F s (rowAt ⟨rowNum c.control i a b,rowNum_bound c.control i a b⟩)

theorem initial_step (F : List Bool) :
    nativeStep F initial=⟨{blankPhysical with ih:=1},none,[]⟩ := by
  simp [nativeStep,initial,rowAt_num,blankPhysical,readInput,table,idle,
    update,applyLive,move,write_same,outputAppend]

theorem terminal_freeze (F : List Bool) (s : Configuration) (b : Bool)
    (h : s.status=some b) : nativeStep F s=s := by simp [nativeStep,h]

theorem right_step (F : List Bool) (s : Configuration) (hs : s.status=none)
    (hh : s.physical.ih=F.length+1) :
    nativeStep F s=⟨s.physical,some true,s.output++[true]⟩ := by
  have hn : s.physical.ih≠0 := by omega
  have hlt : ¬s.physical.ih≤F.length := by omega
  have hread : readInput F s.physical.ih=.right := by
    unfold readInput; rw [if_neg hn,if_neg hlt]
  have hmin : min s.physical.ih (F.length+1)=s.physical.ih := by omega
  simp [nativeStep,hs,rowAt_num,hread,table,update,applyLive,
    move,write_same,outputAppend,hmin]

theorem commandRow_live (c : Control) (a b : Sym) (o : Option Command) :
    ∃ c', (commandRow c a b o).next=.live c' ∧
      (commandRow c a b o).mi=.right ∧ (commandRow c a b o).out=.none := by
  cases o with
  | none => exact ⟨c,rfl,rfl,rfl⟩
  | some x =>
    cases h : c.swapped <;> cases x <;>
      simp [commandRow,idle,h]

theorem dataRow_live (c : Control) (a b : Sym) (bit : Bool) :
    ∃ c', (dataRow c bit a b).next=.live c' ∧
      (dataRow c bit a b).mi=.right ∧ (dataRow c bit a b).out=.none := by
  unfold dataRow
  split
  · exact ⟨_,rfl,rfl,rfl⟩
  · apply commandRow_live

theorem scan_head (s : Physical) (b : Bool) :
    (scan s b).ih=s.ih+1 := by
  obtain ⟨c,hc,hm,ho⟩ := dataRow_live s.control (s.a s.ah) (s.b s.bh) b
  cases b <;> simp [scan,bitInput,table,applyRow,hc,applyLive,move,hm]

theorem input_step (F : List Bool) (s : Configuration) (b : Bool)
    (hs : s.status=none) (h0 : 0<s.physical.ih) (h1 : s.physical.ih≤F.length)
    (hb : F.getD (s.physical.ih-1) false=b) :
    nativeStep F s=⟨scan s.physical b,none,s.output⟩ := by
  obtain ⟨c,hc,hm,ho⟩ := dataRow_live s.physical.control
    (s.physical.a s.physical.ah) (s.physical.b s.physical.bh) b
  have hh : ¬s.physical.ih=0 := by omega
  have hmin : min (s.physical.ih+1) (F.length+1)=s.physical.ih+1 := by omega
  have hread : readInput F s.physical.ih=bitInput b := by
    unfold readInput; rw [if_neg hh,if_pos h1,hb]
  cases b <;> simp [nativeStep,hs,rowAt_num,hread,bitInput,
    table,update,hc,hm,ho,scan,applyRow,applyLive,move,hmin,outputAppend]

def nativeSteps (F : List Bool) (s : Configuration) : Nat → Configuration
  | 0 => s
  | n+1 => nativeSteps F (nativeStep F s) n

theorem native_prefix (P L S : List Bool) (s : Physical) (out : List Bool)
    (h : s.ih=P.length+1) :
    nativeSteps (P++L++S) ⟨s,none,out⟩ L.length =
      ⟨run s L,none,out⟩ := by
  induction L generalizing P s with
  | nil => rfl
  | cons b bs ih =>
    have h0 : 0<s.ih := by omega
    have h1 : s.ih≤(P++b::bs++S).length := by simp; omega
    have hb : (P++b::bs++S).getD (s.ih-1) false=b := by
      rw [show s.ih-1=P.length by omega]
      simp [List.append_assoc]
    have hs := input_step (P++b::bs++S) ⟨s,none,out⟩ b rfl h0 h1 hb
    have hd : (scan s b).ih=(P++[b]).length+1 := by rw [scan_head,h]; simp [Nat.add_assoc]
    rw [List.length_cons,nativeSteps,hs]
    change nativeSteps (P++b::bs++S) ⟨scan s b,none,out⟩ bs.length =
      ⟨run (scan s b) bs,none,out⟩
    simpa [List.append_assoc] using ih (P++[b]) (scan s b) hd

/-- Any raw command prefix of a host is reached at exactly elapsed 1+96N:
    actual sentinel move, indexed native rows, genuine work-tape actions. -/
theorem native_stream_checkpoint (cs : List Command) (tail : List Bool) :
    let F := rawStream cs++tail
    let t := nativeSteps F initial (1+96*cs.length)
    project t.physical=execute (project blankPhysical) cs ∧
      t.status=none ∧ t.output=[] ∧ t.physical.ih=1+96*cs.length := by
  let s := {blankPhysical with ih:=1}
  have hp : s.control.phase=0 := rfl
  have hb : s.control.buffer=0 := rfl
  have hh : s.ih=([ ] : List Bool).length+1 := rfl
  have H := native_prefix [] (rawStream cs) tail s [] hh
  have H' := physical_stream s cs hp hb
  have hn : 1+96*cs.length=(rawStream cs).length+1 := by rw [rawStream_length]; omega
  dsimp
  rw [hn,nativeSteps,initial_step]
  change project (nativeSteps (rawStream cs++tail) ⟨s,none,[]⟩ (rawStream cs).length).physical=_ ∧ _
  simp only [List.nil_append] at H
  rw [H]
  exact ⟨H'.1,rfl,rfl,H'.2.2.2.trans hn⟩

theorem nativeSteps_last (F : List Bool) (s : Configuration) (n : Nat) :
    nativeSteps F s (n+1)=nativeStep F (nativeSteps F s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [nativeSteps]; exact ih (nativeStep F s)

/-- Verification of a supplied bounded history determines its genuine
    indexed-table run at every represented step. -/
theorem supplied_history (F : List Bool) (R : Nat→Configuration) (N : Nat)
    (hi : R 0=initial) (hr : ∀ n, n<N → R (n+1)=nativeStep F (R n)) :
    ∀ n, n≤N → R n=nativeSteps F initial n := by
  intro n
  induction n with
  | zero => intro _; exact hi
  | succ n ih =>
    intro h
    rw [hr n (by omega),ih (by omega),nativeSteps_last]

theorem supplied_stream_checkpoint (cs : List Command) (tail : List Bool)
    (R : Nat→Configuration) (hi : R 0=initial)
    (hr : ∀ n, n<1+96*cs.length → R (n+1)=nativeStep (rawStream cs++tail) (R n)) :
    let t := R (1+96*cs.length)
    project t.physical=execute (project blankPhysical) cs ∧ t.status=none ∧
      t.output=[] ∧ t.physical.ih=1+96*cs.length := by
  dsimp
  rw [supplied_history _ R _ hi hr _ (Nat.le_refl _)]
  exact native_stream_checkpoint cs tail

end ATGPaperIIINative
-- Kernel dependency audit for all new theorem declarations.
#print axioms ATGPaperIIINative.sym_bit
#print axioms ATGPaperIIINative.code_bound
#print axioms ATGPaperIIINative.decode_encode
#print axioms ATGPaperIIINative.word_length
#print axioms ATGPaperIIINative.decoder_word
#print axioms ATGPaperIIINative.write_same
#print axioms ATGPaperIIINative.write_bit
#print axioms ATGPaperIIINative.command_physical
#print axioms ATGPaperIIINative.scan_nonfinal
#print axioms ATGPaperIIINative.run_append
#print axioms ATGPaperIIINative.prefix_physical
#print axioms ATGPaperIIINative.proj_withDecoder
#print axioms ATGPaperIIINative.final_scan
#print axioms ATGPaperIIINative.word_split
#print axioms ATGPaperIIINative.preword_length
#print axioms ATGPaperIIINative.preword_decode
#print axioms ATGPaperIIINative.final_fields
#print axioms ATGPaperIIINative.physical_word
#print axioms ATGPaperIIINative.rawStream_length
#print axioms ATGPaperIIINative.physical_stream
#print axioms ATGPaperIIINative.ctrlNum_bound
#print axioms ATGPaperIIINative.ctrlNum_decode
#print axioms ATGPaperIIINative.ctrlDecode_num
#print axioms ATGPaperIIINative.symNum_bound
#print axioms ATGPaperIIINative.inputNum_bound
#print axioms ATGPaperIIINative.symDecode_num
#print axioms ATGPaperIIINative.inputDecode_num
#print axioms ATGPaperIIINative.symNum_decode
#print axioms ATGPaperIIINative.inputNum_decode
#print axioms ATGPaperIIINative.rowNum_bound
#print axioms ATGPaperIIINative.rowAt_num
#print axioms ATGPaperIIINative.destNum_bound
#print axioms ATGPaperIIINative.digits_length
#print axioms ATGPaperIIINative.digitValue_digits
#print axioms ATGPaperIIINative.digits_roundtrip
#print axioms ATGPaperIIINative.rowBits_length
#print axioms ATGPaperIIINative.every_row_legal
#print axioms ATGPaperIIINative.row_fields_roundtrip
#print axioms ATGPaperIIINative.actual_destination_width
#print axioms ATGPaperIIINative.rowTable_length
#print axioms ATGPaperIIINative.rowTable_lookup
#print axioms ATGPaperIIINative.row_bits_total
#print axioms ATGPaperIIINative.rawTable_length
#print axioms ATGPaperIIINative.row_slice
#print axioms ATGPaperIIINative.raw_lookup
#print axioms ATGPaperIIINative.initialControl_num
#print axioms ATGPaperIIINative.initial_step
#print axioms ATGPaperIIINative.terminal_freeze
#print axioms ATGPaperIIINative.right_step
#print axioms ATGPaperIIINative.commandRow_live
#print axioms ATGPaperIIINative.dataRow_live
#print axioms ATGPaperIIINative.scan_head
#print axioms ATGPaperIIINative.input_step
#print axioms ATGPaperIIINative.native_prefix
#print axioms ATGPaperIIINative.native_stream_checkpoint
#print axioms ATGPaperIIINative.nativeSteps_last
#print axioms ATGPaperIIINative.supplied_history
#print axioms ATGPaperIIINative.supplied_stream_checkpoint
