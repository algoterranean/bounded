namespace D2130Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.G2036 D2130
-- Actual satisfying resolution fixture, all four assignments.
-- Parents {0,2} and {1,3}, pivot 0/1, result {2,3}.
#eval (evalCode resCode (fun j=> (#[5,10,12,0] : Array Nat)[j.val]!),
  (List.range 4).all fun A =>
    let x := evalCode satCode (Fin.cases 5 (fun _=>A))
    let y := evalCode satCode (Fin.cases 10 (fun _=>A))
    let z := evalCode satCode (Fin.cases 12 (fun _=>A))
    x != 1 || y != 1 || z==1)
-- Actual paid suffix-zero persistence controls.
#eval (((List.range 16).all fun a=> (List.range 8).all fun k=> (List.range 8).all fun j=>
  !(k≤j && msp a k==0) || msp a j==0),1024)
-- A true original base mask and proof row mask2 under assignment1.
#eval (evalCode (flagScan baseSatFlag) (fun j=> (#[1,4,2,1] : Array Nat)[j.val]!),
       evalCode baseSatFlag (fun j=> (#[0,4,2,1] : Array Nat)[j.val]!),
       evalCode (flagScan rowSatFlag) (fun j=> (#[1,4,2,1] : Array Nat)[j.val]!),
       evalCode rowSatFlag (fun j=> (#[0,4,2,1] : Array Nat)[j.val]!))
-- Unsatisfied same input masks under assignment 0.
#eval (evalCode (flagScan baseSatFlag) (fun j=> (#[1,4,2,0] : Array Nat)[j.val]!),
       evalCode (flagScan rowSatFlag) (fun j=> (#[1,4,2,0] : Array Nat)[j.val]!))
end D2130Controls
