import Unique
open D2186Std ATG.BinaryPVFormation ATG.BinaryPVCut R2161 R2121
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
#eval ([(1,2,2,1),(3,2,2,1),(3,2,4,2),(7,2,4,2),(3,2,8,3)] : List (Nat×Nat×Nat×Nat)).map
  fun (q,b,y,T) =>
    let W:=eagerCode packCode #[q,b,y,T]
    (eagerCode frameClockCode #[q,b,y,T,W],
      PaperI.Native.checkPackedClock b T (q/2).size (numWord W),
      eagerCode frameClockCode #[q,b,y,T,W+1],
      PaperI.Native.checkPackedClock b T (q/2).size (numWord (W+1)))
