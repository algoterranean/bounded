namespace D2162Controls
open ATG.BinaryPVFormation ATG.G2036 D2154 D2162 D2138Controls

def K (q b B : Nat) := eagerCode cappedCode #[q,b,B]
def J (q p : Nat) := eagerTerm (joinClock (.var 0 : Term 2) (.var 1)) #[q,p]
def P (B x k : Nat) := eagerTerm (boundedPow (.var 0 : Term 2) (.var 1) k) #[B,x]
def RC (k q : Nat) := eagerTerm (repeatClock k (.var 0 : Term 1)) #[q]
#eval (((List.range 16).all fun q=> (List.range 4).all fun b=> (List.range 9).all fun B=>
  !(2≤b && 1≤B) || min B (q.size+1)≤K q b B),576)
#eval (((List.range 16).all fun q=> (List.range 15).all fun p=>
  (J q (p+1)).size == (p+1).size + q.size),240)
#eval (((List.range 8).all fun q=> (List.range 7).all fun p=> (List.range 4).all fun b=>
  (List.range 6).all fun B=> B==0 || K (J q (p+1)) b B == min B (K q b B*K (p+1) b B)),1344)
#eval (((List.range 6).all fun r=> (List.range 5).all fun q0=> (List.range 5).all fun T=>
  (List.range 12).all fun S=>
    let q:=q0+1; let B:=max 1 (max S T)
    !(1≤S && 1≤T && K q 2 T==T && S≤min B (r.size+1)*T) || K (J r q) 3 S==S),1800)
#eval (((List.range 5).all fun k=> (List.range 7).all fun q0=>
  let q:=q0+1
  (RC k q).size == k*q.size && K (RC k q) 3 23 == P 23 (K q 3 23) k),35)
#eval (((List.range 3).all fun k=> (List.range 3).all fun q0=> (List.range 3).all fun u0=>
  (List.range 4).all fun x=> (List.range 4).all fun m=> (List.range 5).all fun S=>
    let q:=q0+1; let u:=u0+1; let B:=13
    !(1≤S && min B x ≤ K q 2 B && min B m ≤ K u 2 B && S≤min B (P B x k*m)) ||
      K (J (RC k q) u) 2 S==S),2160)
-- ROOT2151 genuine measured elapsed and chosen degree: qCore size 5,
-- three copies and one extra carrier of size 3 yield actual 18 paid bits.
#eval let q:=16; let u:=4; let d:=J (RC 3 q) u
  (d.size, K d 4 365, min 365 (P 365 7 3*3))
end D2162Controls
