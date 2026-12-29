namespace D2122Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.G2036 D2122
#eval (((List.range 8).all fun p => (List.range 8).all fun a => (List.range 8).all fun assignment =>
  let args : Args 3 := Fin.cases p (Fin.cases a (fun _=>assignment))
  let h := evalCode satScan args
  let i := evalCode witScan args
  h != 1 || (i<Nat.size p && (msp a i)%2==1 && i%2==(msp assignment (i/2))%2)),512)
#eval (((List.range 8).all fun p => (List.range 8).all fun a => (List.range 8).all fun assignment =>
  let h := evalCode satScan (Fin.cases p (Fin.cases a (fun _=>assignment)))
  h != 1 || evalCode satCode (Fin.cases a (fun _=>assignment))==1),512)
#eval (((List.range 8).all fun a => (List.range 8).all fun b => (List.range 8).all fun assignment =>
  let h := evalCode weakCode (Fin.cases a (fun _=>b))
  let sa := evalCode satCode (Fin.cases a (fun _=>assignment))
  let sb := evalCode satCode (Fin.cases b (fun _=>assignment))
  h != 1 || sa != 1 || sb==1),512)
#eval (((List.range 16).all fun pivot => (List.range 16).all fun assignment =>
  let x := evalTerm (flipT (.var 0 : Term 1)) (fun _=>pivot)
  !(pivot%2==((msp assignment (pivot/2))%2) && x%2==((msp assignment (x/2))%2))),256)
-- Actual resolution eliminates 0/1 pivot pair from {0,2} and {1}, leaving {2}.
#eval (evalCode resCode (fun j=> (#[5,2,4,0] : Array Nat)[j.val]!),
       evalTerm (resLiteralAt (.var 0 : Term 5) (.var 1) (.var 2) (.var 3) (.var 4))
         (fun j=> (#[2,5,2,4,0] : Array Nat)[j.val]!))
end D2122Controls
