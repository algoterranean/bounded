namespace D2138Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.G2036 D2130 D2138
-- Original three-row receipt: input masks 5 and 6, resolve pivot 0/1
-- to actual mask 4. Three-bit packed fields; rows use 15 bits each.
def bPack : Nat := 5+6*8
def rPack : Nat := 5+70*2^15+524*2^30
def gPack : Nat := 2+4*8
-- Literal same formed syntax with eager array arguments: unlike lazy
-- evalCode's repeated argument closures, each argument is computed once.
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
#eval (eagerCode resCode #[5,6,4,0], evalCode resCode (fun j=> (#[5,6,4,0] : Array Nat)[j.val]!))
def originalProof : Nat :=
  eagerCode proofCode #[4,4,bPack,2,rPack,3]
def originalGoal : Nat :=
  eagerCode goalCode #[1,4,rPack,4,gPack]
#eval (originalProof,originalGoal)
-- All assignments satisfying both bases satisfy the full three-row conjunction
-- and desired resolution output. Paid carriers 0,1,2,4 have 0..3 row steps.
#eval ((List.range 4).all fun A=>
  let base := eagerCode (flagScan baseSatFlag) #[2,4,bPack,A]
  let rows := eagerCode (flagScan rowSatFlag) #[4,4,rPack,A]
  let goal := eagerCode satCode #[4,A]
  base != 1 || (rows==1 && goal==1))
#eval ((List.range 4).map fun A=>
  (eagerCode (flagScan baseSatFlag) #[2,4,bPack,A],
   eagerCode (flagScan rowSatFlag) #[4,4,rPack,A],
   eagerCode satCode #[4,A]))
#eval (eagerCode goalCode #[1,4,rPack,4,2+5*8])
end D2138Controls
