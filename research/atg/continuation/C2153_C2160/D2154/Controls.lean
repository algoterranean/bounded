namespace D2154Controls
open ATG.BinaryPVFormation ATG.G2036 D2154 D2138Controls
def carrier (d : Nat) := if d==0 then 0 else 2^(d-1)
def standardCap (a B : Nat) : Nat → Nat
  | 0=>min B 1
  | d+1=>min B (a*standardCap a B d)
-- Same formed exact Code recurrence as the old D2034 paid clock, with
-- existing G2036 comparator rather than the historical leLoop.
#eval (((List.range 5).all fun a=> (List.range 10).all fun B=> (List.range 7).all fun d=>
  let q := carrier d
  let v := eagerCode cappedCode #[q,a,B]
  v==standardCap a B d && v==eagerCode D2034.paidCode #[q,a,B]),350)
#eval (((List.range 4).all fun b=> (List.range 4).all fun a=> (List.range 6).all fun B=>
  (List.range 6).all fun D=> (List.range 5).all fun d=>
  !(1≤B && B≤D && b≤a) || eagerCode cappedCode #[carrier d,b,B]≤eagerCode cappedCode #[carrier d,a,D]),2880)
#eval (((List.range 4).all fun b=> (List.range 7).all fun C=> (List.range 7).all fun B=> (List.range 5).all fun d=>
  !(1≤C && C≤B) || min C (eagerCode cappedCode #[carrier d,b,B]) == eagerCode cappedCode #[carrier d,b,C]),980)
#eval (((List.range 4).all fun b=> (List.range 4).all fun a=> (List.range 6).all fun T=>
  (List.range 6).all fun S=> (List.range 5).all fun d=>
  !(1≤S && S≤T && b≤a && eagerCode cappedCode #[carrier d,b,T]==T) ||
  eagerCode cappedCode #[carrier d,a,S]==S),2880)
-- Large represented d=18 and elapsed 365 from ROOT2151 physical control.
#eval (eagerCode cappedCode #[carrier 18,4,365],eagerCode D2034.paidCode #[carrier 18,4,365])
end D2154Controls
