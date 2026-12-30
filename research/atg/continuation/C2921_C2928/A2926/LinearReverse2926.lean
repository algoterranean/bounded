import PaperIIConventionalNativeController
namespace A2926
open PaperI.Native ATG.PaperII
open Loader ConventionalNativeController

def denseCharge (n : Nat) : Nat := (n+1)*(width n+1)

theorem compiled_width (n : Nat) : width (total n)≤width n+5 := by
  have h : total n+1<2^(width n+5) := by
    rw [Nat.pow_add]
    have h1 : total n+1≤32*(n+1) := by unfold total; omega
    have h2 := Nat.mul_lt_mul_of_pos_left (width_bound n) (by decide : 0<32)
    have h3 : 2^(width n)*2^5=32*2^(width n) := by rw [show 2^5=32 by decide,Nat.mul_comm]
    rw [h3]
    omega
  have hlog := (Nat.log2_lt (by omega : total n+1≠0)).2 h
  unfold width at hlog ⊢
  omega

theorem denseCharge_le (n : Nat) (hn : 1≤n) : denseCharge n≤4*n*width n := by
  unfold denseCharge
  have hw : 1≤width n := by simp [width]
  have h := Nat.mul_le_mul (show n+1≤2*n by omega) (show width n+1≤2*width n by omega)
  have he : (2*n)*(2*width n)=4*n*width n := by
    rw [show 4=2*2 by decide]
    ac_rfl
  exact h.trans_eq he

/-- The actual native reverse compiler uses only a linear multiple of
the ordinary dense destination-field charge, including literal markers. -/
theorem native_serial_linear {n : Nat} (M : PNP.TM.TM n) :
    (markedCode .decision (PCMDecisionFull.code (spec M))).length ≤
      1000000*denseCharge n := by
  rw [serialize_length _ _ (PCMDecisionFull.code_legal _),decision_scans,rowWidth]
  change total n+2+total n*972*(width (total n)+22) ≤ _
  have hq : total n≤24*(n+1) := by unfold total; omega
  have hqr : total n+2≤26*(n+1) := by unfold total; omega
  have hrow : width (total n)+22≤27*(width n+1) := by have hh:=compiled_width n; omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_right 972 hq) hrow
  have hmul : (24*(n+1))*972*(27*(width n+1)) = 629856*denseCharge n := by
    unfold denseCharge
    rw [show 629856=24*972*27 by decide]
    ac_rfl
  rw [hmul] at hm
  have hd : 26*(n+1)≤26*denseCharge n := by
    have hh : n+1≤denseCharge n := by
      unfold denseCharge
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul_left _ hh
  omega

theorem native_serial_exact {n : Nat} (M : PNP.TM.TM n) :
    parseMarked .decision (markedCode .decision (PCMDecisionFull.code (spec M)))=
      some (PCMDecisionFull.code (spec M)) :=
  serialize_exact _ _ (PCMDecisionFull.code_legal _)

/-- Source linear affine clock can be absorbed into three additional
degree bits, for the same raw SAT input and any positive unary degree. -/
theorem clock_slack (n t d : Nat) (hd : 0<d) (ht : t≤(n+2)^d) :
    3*n+3+2*t≤(n+2)^(d+3) := by
  have hb : n+2≤(n+2)^d := by
    exact Nat.le_self_pow (by omega) _
  rw [Nat.pow_add]
  have h8 : 8≤(n+2)^3 := by
    simpa only [show (2:Nat)^3=8 by decide] using Nat.pow_le_pow_left (by omega : 2≤n+2) 3
  have hmul := Nat.mul_le_mul_left ((n+2)^d) h8
  rw [Nat.mul_comm ((n+2)^d) 8] at hmul
  omega

/- A literal ordinary dense binary serialization of the conventional
single-tape machine. Unary header followed by initial state and four
transition rows per running state, in a fixed public order. -/
open PNP.TM in
def destId {n : Nat} : MachineState n → Nat
| .running q => q.val
| .halted .accept => n
| .halted .reject => n+1

open PNP.TM in
def symId : Symbol → Nat
| .zero=>0 | .one=>1 | .blank=>2 | .mark=>3

open PNP.TM in
def dirId : Direction → Nat
| .left=>0 | .stay=>1 | .right=>2

open PNP.TM in
def denseRow {n : Nat} (r : Transition n) : Word :=
  beBits (width n) (destId r.nextState) ++ beBits 2 (symId r.write) ++ beBits 2 (dirId r.move)

open PNP.TM in
def stateBlock {n : Nat} (M : TM n) (q : Fin n) : Word :=
  denseRow (M.transition q .zero) ++ denseRow (M.transition q .one) ++
  denseRow (M.transition q .blank) ++ denseRow (M.transition q .mark)

open PNP.TM in
def denseSource {n : Nat} (M : TM n) : Word :=
  mark (List.replicate n true ++ [false] ++ beBits (width n) M.start.val ++
    blocks (stateBlock M) (List.finRange n))

theorem denseSource_length {n : Nat} (M : PNP.TM.TM n) :
    (denseSource M).length = n+2+width n+n*(4*(width n+4)) := by
  have hb (q : Fin n) : (stateBlock M q).length=4*(width n+4) := by
    simp [stateBlock,denseRow,beBits_length]
    omega
  simp only [denseSource,mark,List.length_append,List.length_replicate,List.length_cons,List.length_nil,beBits_length]
  rw [blocks_length (stateBlock M) (List.finRange n) _ (fun q _ => hb q)]
  simp
  omega

theorem actual_compilation_linear {n : Nat} (M : PNP.TM.TM n) :
    (markedCode .decision (PCMDecisionFull.code (spec M))).length ≤
      1000000*(denseSource M).length := by
  have hn : 1≤n := by have h := M.start.isLt; omega
  have hd := denseCharge_le n hn
  have hds : 4*n*width n≤(denseSource M).length := by
    rw [denseSource_length]
    have hm := Nat.mul_le_mul_left n (show 4*width n≤4*(width n+4) by omega)
    rw [←Nat.mul_assoc, Nat.mul_comm n 4] at hm
    omega
  exact (native_serial_linear M).trans (Nat.mul_le_mul_left _ (hd.trans hds))

open PNP.TM in
def readDenseDest (n v : Nat) : Option (MachineState n) :=
  if h:v<n then some (.running ⟨v,h⟩)
  else if v=n then some (.halted .accept)
  else if v=n+1 then some (.halted .reject) else none

open PNP.TM in
def readDenseSym : Nat → Option Symbol
| 0=>some .zero | 1=>some .one | 2=>some .blank | 3=>some .mark | _=>none

open PNP.TM in
def readDenseDir : Nat → Option Direction
| 0=>some .left | 1=>some .stay | 2=>some .right | _=>none

open PNP.TM in
theorem readDenseDest_exact {n : Nat} (s : MachineState n) :
    readDenseDest n (destId s)=some s := by
  cases s with
  | running q => simp [readDenseDest,destId,q.isLt]
  | halted h => cases h <;> simp [readDenseDest,destId]

open PNP.TM in
theorem destId_bound {n : Nat} (s : MachineState n) : destId s<2^(width n) := by
  have h:=width_bound n
  cases s with
  | running q => simp [destId]; have hq:=q.isLt; omega
  | halted b => cases b <;> simp [destId] <;> omega

open PNP.TM in
def decodeDenseRow (n : Nat) (w : Word) : Option (Transition n) := do
  if w.length≠width n+4 then none else
  let s ← readDenseDest n (beValue (w.take (width n)))
  let a ← readDenseSym (beValue ((w.drop (width n)).take 2))
  let m ← readDenseDir (beValue ((w.drop (width n+2)).take 2))
  some ⟨s,a,m⟩

open PNP.TM in
theorem denseRow_roundtrip {n : Nat} (r : Transition n) :
    decodeDenseRow n (denseRow r)=some r := by
  rcases r with ⟨s,a,m⟩
  let b:=beBits (width n) (destId s)
  let c:=beBits 2 (symId a)
  let d:=beBits 2 (dirId m)
  have hb : b.length=width n := beBits_length _ _
  have hc : c.length=2 := beBits_length _ _
  have hd : d.length=2 := beBits_length _ _
  have htake : ((b++c)++d).take (width n)=b := by
    rw [List.append_assoc,←hb]; exact List.take_left
  have hdrop : ((b++c)++d).drop (width n)=c++d := by
    rw [List.append_assoc,←hb]; exact List.drop_left
  have hsecond : ((b++c)++d).drop (width n+2)=d := by
    rw [←List.drop_drop,hdrop,←hc]; exact List.drop_left
  change decodeDenseRow n ((b++c)++d)=some ⟨s,a,m⟩
  unfold decodeDenseRow
  have hlen : ((b++c)++d).length=width n+4 := by simp [hb,hc,hd]
  rw [hlen,if_neg (by simp),htake,hdrop,hsecond]
  rw [show (c++d).take 2=c by rw [←hc]; exact List.take_left]
  rw [show d.take 2=d by rw [←hd]; simp]
  rw [show beValue b=destId s from beBits_value _ _ (destId_bound s)]
  rw [readDenseDest_exact]
  have ha : beValue c=symId a := beBits_value _ _ (by cases a <;> decide)
  have hm : beValue d=dirId m := beBits_value _ _ (by cases m <;> decide)
  rw [ha,hm]
  cases a <;> cases m <;> rfl

#print axioms compiled_width
#print axioms denseCharge_le
#print axioms native_serial_linear
#print axioms native_serial_exact
#print axioms clock_slack
#print axioms denseSource_length
#print axioms actual_compilation_linear
#print axioms denseRow_roundtrip
end A2926
