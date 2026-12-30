import Receipt
namespace G2188Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.G2036 D2122
open G2188Walk G2188Maps G2188Receipt
-- Actual eager AST evaluator from the original formed-code controls.
mutual
partial def eagerCode {n : Nat} (f : Code n) (x : Array Nat) : Nat :=
 match f with
 | .zero => 0
 | .succ => x[0]!+1
 | .add => x[0]!+x[1]!
 | .mul => x[0]!*x[1]!
 | .len => (x[0]!).size
 | .msp => msp x[0]! x[1]!
 | .smash => smash x[0]! x[1]!
 | .compose t => eagerTerm t x
 | .notation g h0 h1 b => eagerRec g h0 h1 b (x.extract 1 x.size) x[0]!
partial def eagerTerm {n : Nat} (t : Term n) (x : Array Nat) : Nat :=
 match t with
 | .var j => x[j.val]!
 | .app (n:=k) f ts => eagerCode f (Array.ofFn (fun j : Fin k=>eagerTerm (ts j) x))
partial def eagerRec {n : Nat} (g : Code n) (h0 h1 : Code (n+2)) (b : Code (n+1))
 (x : Array Nat) (y : Nat) : Nat :=
 if y==0 then capValue (eagerCode g x) (eagerCode b (#[0]++x))
 else
   let u:=y/2
   let z:=eagerRec g h0 h1 b x u
   capValue (eagerCode (if y%2==0 then h0 else h1) (#[z,u]++x)) (eagerCode b (#[y]++x))
end

def names (n mask:Nat):List Nat :=(List.range n).filter (fun i=> mask.testBit i)
def pack (bs:List Bool):Nat :=
 (bs.zipIdx.foldl (fun a (b,i)=>a+(if b then 2^i else 0)) 0)+2^bs.length
def expectProject (n m w:Nat):Nat:=pack ((names n m).map w.testBit)
def expectLift (n m a:Nat):Nat:=
 pack ((List.range n).map fun i=>if m.testBit i then a.testBit ((names i m).length) else false)
def controls (n:Nat):Bool:=
 let q:=2^n-1
 (List.range (2^n)).all fun m=>
  (List.range (2^n)).all fun w0=>
    let w:=2^n+w0
    let p:=eagerCode projectCode #[q,m,w]
    p==expectProject n m w &&
    eagerCode liftCode #[q,m,p]==expectLift n m p &&
    eagerCode projectCode #[q,m,eagerCode liftCode #[q,m,p]]==p
#eval ((List.range 5).all controls, (List.range 5).foldl (fun a n=>a+4^n) 0)
def liftControls (n:Nat):Bool:=
 let q:=2^n-1
 (List.range (2^n)).all fun m=>
  let r:=(names n m).length
  (List.range (2^r)).all fun a0=>
   let a:=2^r+a0
   let v:=eagerCode liftCode #[q,m,a]
   v==expectLift n m a && eagerCode projectCode #[q,m,v]==a && v.size==n+1
#eval ((List.range 5).all liftControls, (List.range 5).foldl (fun a n=>a+3^n) 0)

-- Three genuine G2180 marked raws, little-endian payload with high
-- marker, same κ=51792 on this finite fixture subset.  The constant
-- candidate and finite metadata lookup here are deliberately fixture
-- only; no claim a general formed κ or rawVal implementation.
def litAux {n:Nat}:Nat→Nat→Term n
 | 0,_=>C0
 | k+1,v=>if v%2==1 then succT (mulT C2 (litAux k (v/2))) else mulT C2 (litAux k (v/2))
def lit {n:Nat}(v:Nat):Term n:=litAux v.size v
def fixtureK : Code 1:=.compose (lit 51792)
def legal : Code 1:=.compose C1
def yesVal : Code 2:=.compose C1
def noVal : Code 2:=.compose C0
def width : Code 1:=.compose (chooseT (eqT (.var 0) (lit 51792)) (lit 1)
 (chooseT (eqT (.var 0) (lit 414288)) (lit 3) (lit 7)))
def mask : Code 1:=.compose (chooseT (eqT (.var 0) (lit 51792)) (lit 1)
 (chooseT (eqT (.var 0) (lit 414288)) (lit 2) (lit 4)))
#eval [51792,414288,3314256].map fun f=>
 (f,eagerCode (selectedCode false fixtureK legal) #[f],eagerCode (receiptCode false fixtureK legal) #[f,51792])
#eval let f:=414288
 (eagerCode (challengeCode false fixtureK legal width mask yesVal) #[f,6],
  eagerCode (challengeCode false fixtureK legal width mask noVal) #[f,6],
  eagerCode (witnessCode false fixtureK legal width mask) #[f,3])
#eval let f:=3314256
 (eagerCode (challengeCode false fixtureK legal width mask yesVal) #[f,15],
  eagerCode (challengeCode false fixtureK legal width mask noVal) #[f,15],
  eagerCode (witnessCode false fixtureK legal width mask) #[f,15])
#eval [51792,414288,3314256].map fun f=>eagerCode (selectedCode true fixtureK legal) #[f]
end G2188Controls
