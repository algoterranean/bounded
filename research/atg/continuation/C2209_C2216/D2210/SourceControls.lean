import Z2163base
namespace D2210SourceControls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.G2036 D2130 D2138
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

def unitMask (i s : Nat) : Nat := 2^(2*i+(s/2^i)%2)
def packBase (m s : Nat) : Nat :=
  (List.range m).foldl (fun z i=>z+unitMask i s * 2^(2*m*i)) 0
-- Actual original unscaled mask clause product, Boolean state throughout,
-- exact cross incidence of all singleton-CNF formulas and assignments.
#eval ((List.range 8).all fun s=>(List.range 8).all fun a=>
  eagerCode (flagScan baseSatFlag) #[4,32,packBase 3 s,a] ==
    (if s==a then 1 else 0),64)
#eval ((List.range 16).all fun s=>(List.range 16).all fun a=>
  eagerCode (flagScan baseSatFlag) #[8,128,packBase 4 s,a] ==
    (if s==a then 1 else 0),256)
-- Genuine three-literal masks: per-slot local truth, actual global scan.
#eval ((List.range 16).all fun a=>
  let b:= (2+4+32)+ (1+8+128)*256+ (8+16+64)*65536
  let each := (List.range 3).all fun i=>eagerCode baseSatFlag #[i,128,b,a]==1
  each == (eagerCode (flagScan baseSatFlag) #[4,128,b,a]==1),16)
end D2210SourceControls
