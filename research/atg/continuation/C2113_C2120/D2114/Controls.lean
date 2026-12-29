namespace D2114Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.G2036
#eval (((List.range 16).all fun a => (List.range 16).all fun b =>
  (List.range 8).all fun p =>
    let r := evalCode eqScan (Fin.cases p (Fin.cases a (fun _=>b)))
    (a==b) == (msp a (Nat.size p)==msp b (Nat.size p) && r==1)),2048)
#eval (((List.range 16).all fun a => (List.range 16).all fun b =>
  evalCode eqCode (Fin.cases a (fun _=>b)) == if a==b then 1 else 0),256)
#eval (((List.range 32).all fun a =>
  evalCode zcheckCode (fun _=>a) == if a==0 then 1 else 0),32)
#eval (((List.range 4).all fun p => (List.range 8).all fun a => (List.range 8).all fun b =>
  (List.range 4).all fun assignment =>
  let w := evalCode weakScan (Fin.cases p (Fin.cases a (fun _=>b)))
  let x := evalCode satScan (Fin.cases p (Fin.cases a (fun _=>assignment)))
  let y := evalCode satScan (Fin.cases p (Fin.cases b (fun _=>assignment)))
  w != 1 || x != 1 || y==1),1024)
end D2114Controls
