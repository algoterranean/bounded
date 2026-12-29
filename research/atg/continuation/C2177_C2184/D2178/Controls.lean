namespace D2178Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut D2178 D2138Controls D2170
#eval ((List.range 16).all fun x => (List.range 16).all fun y =>
  let z := eagerCode .smash #[x,y]
  z.size==1+x.size*y.size && eagerCode .smash #[z,1]==2*z &&
  2*z-1<2*z && (2*z-1).size<=z.size)
#eval ((List.range 32).all fun q =>
  let u := eagerTerm (markedDegree (.var 0 : Term 1)) #[q]
  let p := u/2
  u.size==q.size+1 && p.size==q.size &&
  (List.range u.size).all (fun i => u.testBit i) &&
  (List.range p.size).all (fun i => p.testBit i) &&
  u==eagerCode .smash #[p,1]+p)
#eval let u := eagerTerm (newMarked 3 (.var 0 : Term 3) (.var 1) (.var 2)) #[1,1,1]
      let p := u/2
      let y := eagerTerm (markedDegree (.var 0 : Term 1)) #[2^364]
      let x := eagerCode .smash #[u,y]
      (u,u.size,p,p.size,eagerCode D2034.paidCode #[p,4,365],
       eagerCode D2034.paidCode #[0,4,365],y.size,x.size,
       eagerCode .smash #[x,1]==2*x)
end D2178Controls
