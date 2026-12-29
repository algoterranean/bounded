import R2177RowObject
namespace R2177Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms R2169 R2177
-- Literal historical eager evaluator from D2138: same AST and cap rule.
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
    let u := y/2
    let z := eagerRec g h0 h1 b x u
    capValue (eagerCode (if y%2==0 then h0 else h1) (#[z,u]++x)) (eagerCode b (#[y]++x))
end
#eval ((List.range 4).all fun c=>(List.range 4).all fun b=>(List.range 4).all fun T=>
  (List.range 5).all fun j=>eagerCode rowBitCode #[c,b,T+1,j]==(if eagerCode D2034.paidCode #[c,b,T+1]==j then 1 else 0),320)
#eval ((List.range 4).all fun y=>(List.range 3).all fun p=>(List.range 3).all fun a0=>
  let a:=a0+1;let b:=2;let T:=2;let C:=65536
  let w:=eagerCode rowLoop #[y,p,b,T,a,C]
  let off:=a.size-1
  w.size==a.size+y.size &&
    (List.range off).all (fun j=>w.testBit j==a.testBit j) &&
    (List.range y.size).all (fun j=>w.testBit (off+j)==(eagerCode rowBitCode #[p,b,T,j]==1)),36)
end R2177Controls
