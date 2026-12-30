import BinaryPVFormation
/-! Actual intrinsic Code constructors for packed explicit resolution
receipts. Only bounded notation loops on physically supplied words. -/
namespace ATG.G2036
open ATG.BinaryPVFormation
noncomputable section

def C0 {n : Nat} : Term n := .app .zero Fin.elim0
def C1 {n : Nat} : Term n := .app .succ (fun _=> C0)
def C2 {n : Nat} : Term n := .app .succ (fun _=> C1)
def C3 {n : Nat} : Term n := .app .succ (fun _=> C2)
def C4 {n : Nat} : Term n := .app .succ (fun _=> C3)
def C5 {n : Nat} : Term n := .app .succ (fun _=> C4)
def unary {n : Nat} (c : Code 1) (a : Term n) : Term n := .app c (fun _=>a)
def binary {n : Nat} (c : Code 2) (a b : Term n) : Term n :=
 .app c (Fin.cases a (fun _=>b))
def ternary {n : Nat} (c : Code 3) (a b d : Term n) : Term n :=
 .app c (Fin.cases a (Fin.cases b (fun _=>d)))
def quaternary {n : Nat} (c : Code 4) (a b d e : Term n) : Term n :=
 .app c (Fin.cases a (Fin.cases b (Fin.cases d (fun _=>e))))
def addT {n : Nat} := @binary n .add
def mulT {n : Nat} := @binary n .mul
def mspT {n : Nat} := @binary n .msp
def lenT {n : Nat} := @unary n .len
def smashT {n : Nat} := @binary n .smash
def succT {n : Nat} := @unary n .succ
def bit0Code : Code 1 := .notation .zero (.compose C0) (.compose C1) (.compose C1)
def negT {n : Nat} (x : Term n) : Term n := unary bit0Code (succT x)
def xorT {n : Nat} (a b : Term n) : Term n := unary bit0Code (addT a b)
def orT {n : Nat} (a b : Term n) : Term n := xorT (xorT a b) (mulT a b)
def eqBitT {n : Nat} (a b : Term n) : Term n := negT (xorT a b)
def bitT {n : Nat} (a i : Term n) : Term n := unary bit0Code (mspT a i)
def zcheckCode : Code 1 := .notation (.compose C1) (.compose C0) (.compose C0) (.compose C1)
def zeroT {n : Nat} (a : Term n) : Term n := unary zcheckCode a

-- Recurrence receives z=prior value, u=actual binary prefix, parameters.
def eqStep : Code 4 := .compose (mulT (.var 0)
 (eqBitT (bitT (.var 2) (lenT (.var 1))) (bitT (.var 3) (lenT (.var 1)))))
def eqScan : Code 3 := .notation (.compose C1) eqStep eqStep (.compose C1)
def eqCode : Code 2 := .compose (ternary eqScan
 (succT (addT (.var 0) (.var 1))) (.var 0) (.var 1))
def eqT {n : Nat} := @binary n eqCode
def chooseT {n : Nat} (b a c : Term n) : Term n :=
 addT (mulT b a) (mulT (negT b) c)
def lessStep : Code 4 := .compose
 (chooseT
  (eqBitT (bitT (.var 2) (lenT (.var 1))) (bitT (.var 3) (lenT (.var 1))))
  (.var 0) (bitT (.var 3) (lenT (.var 1))))
def lessScan : Code 3 := .notation (.compose C0) lessStep lessStep (.compose C1)
def lessCode : Code 2 := .compose (ternary lessScan
 (succT (addT (.var 0) (.var 1))) (.var 0) (.var 1))
def lessT {n : Nat} := @binary n lessCode

-- Clause mask index 2*(v-1)+positiveBit. A is genuine assignment mask.
def satStep : Code 4 := .compose (orT (.var 0)
 (mulT (bitT (.var 2) (lenT (.var 1)))
   (eqBitT (unary bit0Code (lenT (.var 1)))
      (bitT (.var 3) (mspT (lenT (.var 1)) C1)))))
def satScan : Code 3 := .notation (.compose C0) satStep satStep (.compose C1)
def satCode : Code 2 := .compose (ternary satScan (.var 0) (.var 0) (.var 1))
def weakStep : Code 4 := .compose (mulT (.var 0)
 (orT (negT (bitT (.var 2) (lenT (.var 1)))) (bitT (.var 3) (lenT (.var 1)))))
def weakScan : Code 3 := .notation (.compose C1) weakStep weakStep (.compose C1)
def weakCode : Code 2 := .compose (ternary weakScan (.var 0) (.var 0) (.var 1))

def flipT {n : Nat} (p : Term n) : Term n :=
 addT (mulT C2 (mspT p C1)) (negT (unary bit0Code p))
def resStep : Code 6 := .compose (mulT (.var 0)
 (eqBitT (bitT (.var 4) (lenT (.var 1)))
  (orT (mulT (bitT (.var 2) (lenT (.var 1))) (negT (eqT (lenT (.var 1)) (.var 5))))
       (mulT (bitT (.var 3) (lenT (.var 1))) (negT (eqT (lenT (.var 1)) (flipT (.var 5))))))))
def resScan : Code 5 := .notation (.compose C1) resStep resStep (.compose C1)
def resScanT {n : Nat} (clock a b r p : Term n) : Term n :=
 .app resScan (Fin.cases clock (Fin.cases a (Fin.cases b (Fin.cases r (fun _=>p)))))
def resCode : Code 4 := .compose
 (mulT (mulT (bitT (.var 0) (.var 3)) (bitT (.var 1) (flipT (.var 3))))
 (resScanT (succT (addT (addT (.var 0) (.var 1)) (.var 2))) (.var 0) (.var 1) (.var 2) (.var 3)))

-- Paid low-bit slice: each step writes one bit; actual carrier supplies
-- number of steps, and smash(prefix,1) has that prefix's bitlength+1.
def lowStep : Code 3 := .compose (addT (.var 0)
 (mulT (bitT (.var 2) (lenT (.var 1))) (smashT (.var 1) C1)))
def lowCode : Code 2 := .notation (.compose C0) lowStep lowStep (.compose (smashT (.var 0) C1))
def sliceT {n : Nat} (w a i : Term n) : Term n :=
 binary lowCode w (mspT a (mulT (lenT w) i))

def rowField {n : Nat} (w pack i k : Term n) : Term n :=
 sliceT w pack (addT (mulT C5 i) k)

-- Proof row fields [clause,tag,ref1,ref2,pivot] width |w|.
-- tag 0=input/definition,1=resolution,2=weakening. Actual base premise
-- array is supplied explicitly from the checked raw/definition interface.
def proofStep : Code 7 :=
 let i := lenT (.var 1 : Term 7)
 let w : Term 7 := .var 2
 let base : Term 7 := .var 3
 let bc : Term 7 := .var 4
 let rows : Term 7 := .var 5
 let cap : Term 7 := .var 6
 let result := rowField w rows i C0
 let tag := rowField w rows i C1
 let x := rowField w rows i C2
 let y := rowField w rows i C3
 let pivot := rowField w rows i C4
 let u := rowField w rows x C0
 let v := rowField w rows y C0
 let input := mulT (eqT tag C0) (mulT (lessT x (lenT bc)) (eqT result (sliceT w base x)))
 let res := mulT (eqT tag C1) (mulT (mulT (lessT x i) (lessT y i))
                        (quaternary resCode u v result pivot))
 let weak := mulT (eqT tag C2) (mulT (lessT x i) (binary weakCode u result))
 .compose (mulT (.var 0) (mulT (zeroT (mspT result cap)) (orT input (orT res weak))))
def proofScan : Code 6 := .notation (.compose C1) proofStep proofStep (.compose C1)
-- Inputs [lineCountCarrier,w,basePack,baseCountCarrier,rowPack,litCap].
-- Check every explicit base mask too (same actual literal universe).
def baseStep : Code 5 := .compose (mulT (.var 0) (zeroT (mspT (sliceT (.var 2) (.var 3) (lenT (.var 1))) (.var 4))))
def baseScan : Code 4 := .notation (.compose C1) baseStep baseStep (.compose C1)
def proofCode : Code 6 :=
 let c : Term 6 := .var 0
 let w : Term 6 := .var 1
 let base : Term 6 := .var 2
 let bc : Term 6 := .var 3
 let rows : Term 6 := .var 4
 let cap : Term 6 := .var 5
 .compose (mulT (zeroT (mspT base (mulT (lenT w) (lenT bc))))
 (mulT (zeroT (mspT rows (mulT C5 (mulT (lenT w) (lenT c)))))
 (mulT (negT (zeroT w)) (mulT (quaternary baseScan bc w base cap) (.app proofScan Term.var)))))

-- Goal packed pairs [proof ref, expected clause mask] supplied in actual
-- goal count carrier. Verifies exact reference content and bounds.
def goalStep : Code 6 :=
 let i := lenT (.var 1 : Term 6)
 let w : Term 6 := .var 2
 let rows : Term 6 := .var 3
 let lc : Term 6 := .var 4
 let gs : Term 6 := .var 5
 let j := mulT C2 i
 let idx := sliceT w gs j
 let want := sliceT w gs (succT j)
 .compose (mulT (.var 0) (mulT (lessT idx (lenT lc))
                               (eqT want (rowField w rows idx C0))))
def goalScan : Code 5 := .notation (.compose C1) goalStep goalStep (.compose C1)
def goalCode : Code 5 :=
 let gc : Term 5 := .var 0
 let w : Term 5 := .var 1
 let gs : Term 5 := .var 4
 .compose (mulT (zeroT (mspT gs (mulT C2 (mulT (lenT w) (lenT gc)))))
                 (mulT (negT (zeroT w)) (.app goalScan Term.var)))

end
end ATG.G2036
