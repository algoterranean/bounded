namespace D2090Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.G2036 D2090
-- Independent finite standard arithmetic controls, not object proof premises.
#eval ((List.range 32).all fun a => (List.range 32).all fun b =>
  (!(a < b+1) || a < b || a == b),1024)
#eval (((List.range 32).all fun a => (List.range 16).all fun i =>
  let u := msp a i
  let v := msp (a+1) i
  v == u || v == u+1),512)
#eval (((List.range 16).all fun a => (List.range 16).all fun b =>
  [false,true].all fun u => [false,true].all fun v => [false,true].all fun r =>
    let x := 2*a + (if u then 1 else 0)
    let y := 2*b + (if v then 1 else 0)
    let r' := if u == v then r else v
    ((x<y || (x==y && r)) == (a<b || (a==b && r')))),2048)
#eval (((List.range 16).all fun a => (List.range 16).all fun b =>
  (List.range 4).all fun p => [0,1].all fun r =>
  let u := msp a (Nat.size p) % 2
  let v := msp b (Nat.size p) % 2
  let z := evalCode lessStep (Fin.cases r (Fin.cases p (Fin.cases a (fun _=>b))))
  z == if u == v then r else v),2048)
end D2090Controls
