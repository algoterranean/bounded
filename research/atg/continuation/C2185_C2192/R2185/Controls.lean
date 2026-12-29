import R2185Actual
namespace R2185Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms R2169 R2177 R2185Pack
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
#eval ((List.range 8).all fun p=>(List.range 8).all fun q=>
  p.size != q.size || eagerCode D2034.paidCode #[p,3,5]==eagerCode D2034.paidCode #[q,3,5],64)
#eval ((List.range 5).all fun q=>(List.range 3).all fun b=>(List.range 3).all fun T0=>
  let T:=T0+1;let y:=2^T
  let W:=eagerCode packCode #[q,b,y,T]
  W.size==q.size*y.size+1 && W.testBit (q.size*y.size) &&
    (List.range q.size).all (fun i=>(List.range y.size).all (fun j=>
      let p:=if i==0 then 0 else 2^(i-1)
      W.testBit (i*y.size+j)==(eagerCode rowBitCode #[p,b,T,j]==1))),45)
end R2185Controls
