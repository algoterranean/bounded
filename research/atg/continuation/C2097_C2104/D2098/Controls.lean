namespace D2098Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.G2036
-- All finite controls are independent standard evaluator checks, not object axioms.
#eval (((List.range 24).all fun a => (List.range 24).all fun b =>
  (List.range 16).all fun p =>
    let x := msp a (Nat.size p)
    let y := msp b (Nat.size p)
    let r := evalCode lessScan (Fin.cases p (Fin.cases a (fun _=>b)))
    (a<b) == (x<y || (x==y && r==1))),9216)
#eval (((List.range 64).all fun q => (List.range (q+1)).all fun a => msp a (Nat.size q)==0),2080)
#eval (((List.range 32).all fun a => (List.range 32).all fun b =>
  let r := evalCode lessCode (Fin.cases a (fun _=>b))
  r == if a<b then 1 else 0),1024)
#eval (((List.range 32).all fun a => (List.range 32).all fun b =>
  let r := evalCode lessCode (Fin.cases a (fun _=>b+1))
  let s := evalCode lessCode (Fin.cases a (fun _=>b))
  r==0 || s==1 || a==b),1024)
end D2098Controls
