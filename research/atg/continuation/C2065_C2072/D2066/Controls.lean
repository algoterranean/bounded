namespace D2066Controls
open ATG.BinaryPVFormation ATG.G2036 D2066
noncomputable section
#eval ((List.range 10).all fun a => (List.range 10).all fun b=>
  evalCode lessCode (Fin.cases a (fun _=>b)) == (if a<b then 1 else 0),100)
#eval (([0,1]:List Nat).flatMap fun a => ([0,1]:List Nat).flatMap fun b =>
  ([0,1]:List Nat).map fun c => evalTerm (chooseT (.var 0 : Term 3) (.var 1) (.var 2))
    (fun i=> (#[a,b,c] : Array Nat)[i.val]!))
-- One true goal row (reference 0, expected mask2), width3, proof row mask2.
#eval (evalCode goalCode (fun j=> (#[1,4,2,1,16] : Array Nat)[j.val]!),
       evalCode goalCode (fun j=> (#[1,4,2,1,24] : Array Nat)[j.val]!))
#eval (evalTerm goalLocal1 (fun j=> (#[0,4,2,1,16] : Array Nat)[j.val]!),
       evalTerm goalLocal2 (fun j=> (#[0,4,2,1,16] : Array Nat)[j.val]!))
end
end D2066Controls
