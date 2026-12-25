import PaperIVSeries1083ReferenceCore
import PaperIVSeries1083Gate

/-! Literal fixed-micro-row reference checker. The primary field arena
contains only genuine bounded-width binary words, while all additional
arithmetic work lives in disjoint fixed-size gate blocks. -/
namespace ATG.PaperIVSeries1083
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083.Gate ATG.PaperIVSeries1082.Word
open ATG.PaperIVSeries1080.Candidate (conj)
set_option maxHeartbeats 3000000

def nE (n : Nat) : E := fun d=> Nat.rec (.zero : NTerm) (fun _ a=>.add a .one) n

def kT (l : E) : E := add (mul (nE 6) l) (nE 30)
def hT (l : E) : E := add (mul (nE 3) l) (nE 10)
def strideT (h : E) : E := add (nE 15) (mul (nE 12) h)
def gStrideT (h : E) : E := add (nE 10) (mul (nE 4) h)
def mainCountT (h t : E) : E := add (nE 8) (mul t (strideT h))
def gateBaseT (k h t g : E) : E :=
  add (mainCountT h t) (mul g (add (mul (nE 3) k) (nE 3)))
def stageT (h i : E) : E := add (nE 8) (mul i (strideT h))
def sField (h i : E) (j : Nat) : E := add (stageT h i) (nE j)
def gStage (h i : E) : E := add (nE 2) (mul i (gStrideT h))
def gField (h i : E) (j : Nat) : E := add (gStage h i) (nE j)
def powStart (h i : E) (outer : Bool) : E := add (sField h i 15) (if outer then mul (nE 6) h else zero)
def powField (h i j : E) (outer : Bool) (f : Nat) : E :=
  add (add (powStart h i outer) (mul (nE 6) j)) (nE f)
def powGate (h i j : E) (outer : Bool) (g : Nat) : E :=
  add (add (add (gStage h i) (nE 10)) (if outer then mul (nE 2) h else zero))
    (add (mul (nE 2) j) (nE g))

def clipF (k cap raw dst : E) : P :=
  PaperI.NativeFormula.or
    (PaperI.NativeFormula.and (opLess k raw cap) (opEqual k dst raw))
    (PaperI.NativeFormula.and (PaperI.NativeFormula.not (opLess k raw cap)) (opEqual k dst cap))

def powLiteral (k h t i : E) (outer : Bool) : P :=
  let f:=powField h i
  let g:=powGate h i
  let cap:=sField h i 4
  conj [
    opEqual k (f zero outer 0) (sField h i (if outer then 2 else 1)),
    opEqual k (f zero outer 3) (sField h i (if outer then 3 else 2)),
    all h (fun j=>imp (lt j h) (conj [
      imp (opEqual k (f j outer 0) (nE 4)) (conj [
        opEqual k (f j outer 1) (nE 4),opEqual k (f j outer 2) (nE 4),
        opEqual k (f j outer 3) (nE 3)]),
      imp (PaperI.NativeFormula.not (opEqual k (f j outer 0) (nE 4))) (conj [
        lt (succ j) h,
        opHalf k (f j outer 0) (f (succ j) outer 0),
        opEqual k (f j outer 1) (f (succ j) outer 3),
        opMul k (f j outer 1) (f j outer 1) (f j outer 4) (gateBaseT k h t (g j outer 0)),
        clipF k cap (f j outer 4) (f j outer 2),
        opMul k (f j outer 2) (nE 6) (f j outer 5) (gateBaseT k h t (g j outer 1)),
        imp (opEven k (f j outer 0)) (opEqual k (f j outer 3) (f j outer 2)),
        imp (PaperI.NativeFormula.not (opEven k (f j outer 0))) (clipF k cap (f j outer 5) (f j outer 3))])]))]

def stageLiteral (k h t i : E) : P :=
  let f:=sField h i
  let g:=fun j=>gateBaseT k h t (gField h i j)
  conj [
    opMul k (nE 2) (f 1) (f 5) (g 0),
    opAdd k (f 5) (nE 3) (f 4) (g 1),
    PaperI.NativeFormula.not (opLess k (f 4) (nE 6)),
    opLess k (nE 4) (f 1),
    powLiteral k h t i false,powLiteral k h t i true,
    imp (lt (succ i) t) (conj [
      opLess k (f 3) (f 4),
      opDivMod k (f 3) (f 1) (f 6) (f 7) (g 2),
      opEqual k (f 7) (nE 4),
      opMul k (f 0) (f 6) (f 8) (g 3),
      opAdd k (f 8) (nE 3) (sField h (succ i) 0) (g 4),
      opEqual k (sField h (succ i) 1) (f 3)]),
    imp (eq (succ i) t) (conj [
      opEqual k (f 3) (f 4),
      opMul k (nE 0) (f 0) (f 9) (g 5),
      opMul k (nE 1) (f 0) (f 10) (g 6),
      opDivMod k (f 9) (f 1) (f 11) (f 13) (g 7),
      opDivMod k (f 10) (f 1) (f 12) (f 14) (g 8),
      opAdd k (f 11) (nE 7) (f 12) (g 9)])]

/-- Relate the little-endian primary number field to the actual marked
MSB input payload, without ever introducing the binary magnitude as an
old-language number variable. -/
def inputLiteral (k l : E) : P :=
  conj [eq (len 1) (succ l),bit l 1,
    all (add k k) (fun j=>imp (lt j (add k k))
      (conj [
        imp (lt j l) (existsN l (fun i=>conj [lt i l,eq (succ (add i j)) l,
            iff (bitF (add k k) (nE 0) j) (bit i 1)])),
        imp (le l j) (PaperI.NativeFormula.not (bitF (add k k) (nE 0) j))]))]

def referenceFormula : Formula :=
  let l:=free 0; let t:=free 1; let b:=free 2
  let k:=kT l; let h:=hT l
  let main:=mainCountT h t
  let gc:=add (nE 2) (mul t (gStrideT h))
  let rows:=gateBaseT k h t gc
  let area:=mul rows (succ (add k k))
  (conj [
    lt zero t,le t (add l (nE 3)),le b one,
    eq (len 0) (succ area),bit area 0,
    all main (fun r=>imp (lt r main) (opSmall k r)),
    inputLiteral k l,
    opConst k (nE 3) 1,opConst k (nE 4) 0,opConst k (nE 5) 2,opConst k (nE 6) 10,
    imp (eq b zero) (opConst k (nE 7) 0),imp (eq b one) (opConst k (nE 7) 1),
    opAdd k (nE 0) (nE 3) (nE 1) (gateBaseT k h t (nE 0)),
    opAdd k (nE 1) (nE 1) (nE 2) (gateBaseT k h t (nE 1)),
    opEqual k (sField h zero 0) (nE 3),opEqual k (sField h zero 1) (nE 6),
    all t (fun i=>imp (lt i t) (stageLiteral k h t i))]) 0

end ATG.PaperIVSeries1083
