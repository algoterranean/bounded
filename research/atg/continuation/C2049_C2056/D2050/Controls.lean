namespace D2050Controls
open ATG.BinaryPVFormation ATG.G2036 D2050 D2042
noncomputable section
#eval ((List.range 256).all fun a => evalCode bit0Code (fun _=>a)==a%2 &&
    evalCode zcheckCode (fun _=>a)==(if a=0 then 1 else 0), 512)
#eval (([0,1]:List Nat).flatMap fun a => ([0,1]:List Nat).map fun b => evalCode .mul (Fin.cases a (fun _=>b)))
-- actual one-row opcode0: prior=1, prefix0, width3,baseMask2,
-- baseCountCarrier1,rowPack2 (other fields zero),literalCap2.
#eval (evalTerm proofFactors.1 (fun j=> (#[1,0,4,2,1,2,2] : Array Nat)[j.val]!),
       evalTerm proofFactors.2 (fun j=> (#[1,0,4,2,1,2,2] : Array Nat)[j.val]!),
       evalCode proofStep (fun j=> (#[1,0,4,2,1,2,2] : Array Nat)[j.val]!))
end
end D2050Controls
