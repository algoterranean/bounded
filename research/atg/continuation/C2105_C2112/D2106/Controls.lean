namespace D2106Controls
open ATG.BinaryPVFormation ATG.G2036 D2066 D2074
noncomputable section
-- Original packed one-input proof and one-goal receipts.
#eval (evalCode proofCode (fun j=> (#[1,4,2,1,2,2] : Array Nat)[j.val]!),
       evalTerm (idxCode pIdx1 (C0:Term 7)) (fun j=> (#[1,0,4,2,1,2,2] : Array Nat)[j.val]!),
       evalTerm (idxCode pIdx2 (C0:Term 7)) (fun j=> (#[1,0,4,2,1,2,2] : Array Nat)[j.val]!))
#eval (evalCode goalCode (fun j=> (#[1,4,2,1,16] : Array Nat)[j.val]!),
       evalTerm (idxCode gIdx1 (C0:Term 6)) (fun j=> (#[1,0,4,2,1,16] : Array Nat)[j.val]!),
       evalTerm (idxCode gIdx2 (C0:Term 6)) (fun j=> (#[1,0,4,2,1,16] : Array Nat)[j.val]!))
-- Changed source/goal contents: full checker rejects.
#eval (evalCode proofCode (fun j=> (#[1,4,2,1,3,2] : Array Nat)[j.val]!),
       evalCode goalCode (fun j=> (#[1,4,2,1,24] : Array Nat)[j.val]!))
end
end D2106Controls
