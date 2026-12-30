namespace D2058Controls
open ATG.BinaryPVFormation ATG.G2036 D2058
noncomputable section
#eval ((List.range 10).all fun a => (List.range 10).all fun b=>
  evalCode eqCode (Fin.cases a (fun _=>b)) == (if a=b then 1 else 0),100)
-- Actual small paid proof scan (single real premise tag0). Evaluate all
-- binary word prefixes length <=1 and both local factors independently.
#eval (([0,1]:List Nat).map fun c=>evalCode proofScan (fun j=> (#[c,4,2,1,2,2] : Array Nat)[j.val]!))
#eval (evalTerm proofLocal1 (fun j=> (#[0,4,2,1,2,2] : Array Nat)[j.val]!),
       evalTerm proofLocal2 (fun j=> (#[0,4,2,1,2,2] : Array Nat)[j.val]!))
end
end D2058Controls
