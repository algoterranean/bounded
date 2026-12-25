import PaperIVSeries1082WordMulPack
namespace ATG.PaperIVSeries1083.Gate
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATG.PaperIVSeries1082.Word
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def twice (k : E) : E := add k k
def numer : Nat→E
  | 0 => zero
  | n+1 => succ (numer n)
def sub2 (f : Formula) (a b : E) : P :=
  fun d=>subBound (fun i=>(if i=0 then a else b) d) id f
def sub3 (f : Formula) (a b c : E) : P :=
  fun d=>subBound (fun i=>(if i=0 then a else if i=1 then b else c) d) id f
def sub5 (f : Formula) (a b c x y : E) : P :=
  fun d=>subBound (fun i=>(if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then x else y) d) id f
def sub6 (f : Formula) (a b c x y z : E) : P :=
  fun d=>subBound (fun i=>(if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then x else if i=4 then y else z) d) id f

def opAdd (k x y z aux : E) : P := sub5 addFormula (twice k) x y z aux
def opLess (k x y : E) : P := sub3 lessFormula (twice k) x y
def opEqual (k x y : E) : P := sub3 equalFormula (twice k) x y

def opSmallBase : Formula :=
  let k:=free 0
  let x:=free 1
  (all (twice k) fun j=>imp (and (le k j) (lt j (twice k))) (not (bitF (twice k) x j))) 0
def opSmall (k x : E) : P := sub2 opSmallBase k x

def halfBase : Formula :=
  let k:=free 0
  let x:=free 1
  let z:=free 2
  (all (twice k) fun j=>imp (lt j (twice k))
    (iff (bitF (twice k) z j) (and (lt (succ j) (twice k)) (bitF (twice k) x (succ j))))) 0
def opHalf (k x z : E) : P := sub3 halfBase k x z
def evenBase : Formula := (not (bitF (twice (free 0)) (free 1) zero)) 0
def opEven (k x : E) : P := sub2 evenBase k x

def constBit (v : Nat) (j : E) : P :=
  (List.range v.size).foldr (fun i p=>if v.testBit i then or (eq j (numer i)) p else p)
    (fun _=>.falsum)
def constBase (v : Nat) : Formula :=
  let k:=free 0
  let x:=free 1
  (all (twice k) fun j=>imp (lt j (twice k))
    (iff (bitF (twice k) x j) (constBit v j))) 0
def opConst (k x : E) (v : Nat) : P := sub2 (constBase v) k x

def opMul (k x y z aux : E) : P :=
  and (sub6 mulFormula k x y aux (add aux (succ k)) (add aux (succ (twice k))))
    (opEqual k z (add aux k))
-- q*y stored at aux, matrix rows after it, carry at aux+3k+2.
def opDivMod (k x y q r aux : E) : P :=
  and (opMul k q y aux (succ aux))
    (and (opAdd k aux r x (add aux (succ (succ (add k (twice k))))))
      (opLess k r y))

def val (k : Nat) (W : List Bool) (r : Nat) : Nat := value (2*k) (readRow (2*k) r W)
def ev (n : NEnv listModel) (S : SEnv listModel) (a : E) (d : Nat) : Nat :=
  evalTerm listModel n S (a d)

theorem val_bound (k r : Nat) (W : List Bool) : val k W r<2^(2*k) := value_bound _ _
#print axioms val_bound

end ATG.PaperIVSeries1083.Gate
