namespace D2082Controls
open ATG.BinaryPVFormation ATG.G2036 D2042 D2050 D2082
noncomputable section
#eval ((List.range 32).all fun a => evalCode lessCode (Fin.cases a (fun _=>0)) == 0,32)
#eval ((List.range 16).all fun a => (List.range 16).all fun b =>
  let v := evalCode lessCode (Fin.cases a (fun _=>b+1))
  v==0 || (evalCode lessCode (Fin.cases a (fun _=>b)) ==1 || a==b),256)
#eval ((List.range 16).all fun a => (List.range 16).all fun t =>
  evalTerm (less0Scan (.var 0) (.var 1) : Term 2)
    (Fin.cases t (fun _=>a)) == 0,256)
end
end D2082Controls
