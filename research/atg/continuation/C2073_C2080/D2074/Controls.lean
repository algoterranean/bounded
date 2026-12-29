namespace D2074Controls
open ATG.BinaryPVFormation ATG.G2036 D2074
noncomputable section
#eval ((List.range 16).all fun a=>evalCode lessCode (Fin.cases a (fun _=>0)) == 0,16)
#eval ((List.range 8).all fun a=>(List.range 8).all fun b=>
  let v := evalCode lessCode (Fin.cases a (fun _=>b+1))
  v==0 || (evalCode lessCode (Fin.cases a (fun _=>b)) ==1 || a==b),64)
#eval (evalTerm (idxCode pIdx1 (C0:Term 7)) (fun i=> (#[1,0,4,2,1,2,2]:Array Nat)[i.val]!),
       evalTerm (idxCode pIdx2 (C0:Term 7)) (fun i=> (#[1,0,4,2,1,2,2]:Array Nat)[i.val]!))
#eval (evalTerm (idxCode gIdx1 (C0:Term 6)) (fun i=> (#[1,0,4,2,1,16]:Array Nat)[i.val]!),
       evalTerm (idxCode gIdx2 (C0:Term 6)) (fun i=> (#[1,0,4,2,1,16]:Array Nat)[i.val]!))
end
end D2074Controls
