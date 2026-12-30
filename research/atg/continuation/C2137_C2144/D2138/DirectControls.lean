namespace D2138DirectControls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.G2036 D2130 D2138
-- Original three-row receipt: input masks 5 and 6, resolve pivot 0/1
-- to actual mask 4. Three-bit packed fields; rows use 15 bits each.
def bPack : Nat := 5+6*8
def rPack : Nat := 5+70*2^15+524*2^30
def gPack : Nat := 2+4*8
def originalProof : Nat :=
  evalCode proofCode (fun j=> (#[4,4,bPack,2,rPack,3] : Array Nat)[j.val]!)
def originalGoal : Nat :=
  evalCode goalCode (fun j=> (#[1,4,rPack,4,gPack] : Array Nat)[j.val]!)
#eval (originalProof,originalGoal)
-- All assignments satisfying both bases satisfy the full three-row conjunction
-- and desired resolution output. Paid carriers 0,1,2,4 have 0..3 row steps.
#eval ((List.range 4).all fun A=>
  let base := evalCode (flagScan baseSatFlag) (fun j=> (#[2,4,bPack,A] : Array Nat)[j.val]!)
  let rows := evalCode (flagScan rowSatFlag) (fun j=> (#[4,4,rPack,A] : Array Nat)[j.val]!)
  let goal := evalCode satCode (fun j=> (#[4,A] : Array Nat)[j.val]!)
  base != 1 || (rows==1 && goal==1))
#eval ((List.range 4).map fun A=>
  (evalCode (flagScan baseSatFlag) (fun j=> (#[2,4,bPack,A] : Array Nat)[j.val]!),
   evalCode (flagScan rowSatFlag) (fun j=> (#[4,4,rPack,A] : Array Nat)[j.val]!),
   evalCode satCode (fun j=> (#[4,A] : Array Nat)[j.val]!)))
#eval (evalCode goalCode (fun j=> (#[1,4,rPack,4,2+5*8] : Array Nat)[j.val]!))
end D2138DirectControls
