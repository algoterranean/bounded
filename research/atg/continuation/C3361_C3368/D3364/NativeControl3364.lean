import Dispatcher3364
namespace ATG.PAResearch.D3364
open PNP.Meta.PA
-- Decode syntactic rows from ACTUAL generated DFormula, choosing
-- source-dependent finite branch from independently parsed original row.
-- No general decision procedure for quantified formula truth.
def takeDisj3364 : DFormula→Nat→Option DFormula
 | .imp (.neg a) _,0=>some a
 | .imp (.neg _) b,1=>match b with | .imp (.neg c) _=>some c | _=>none
 | .imp (.neg _) b,2=>match b with | .imp (.neg _) c=>some c | _=>none
 | _,_=>none
def afterGuard3364 : DFormula→Option DFormula
 | .neg (.imp _ (.neg b))=>some b
 | _=>none
def outTerms3364 : Nat→DFormula→Option (List PATerm)
 | 1,.eq _ t=>some [t]
 | n+2,.neg (.imp (.eq _ t) (.neg b))=>do
     let xs←outTerms3364 (n+1) b
     return t::xs
 | _,_=>none
def extractOld3364(side phase slot w v value kind:Nat):Option (List PATerm):=do
  let f:=oldDispatch3364 side phase slot w v
  if !goodSide side v then
    outTerms3364 7 f
  else if phase==18 || phase==19 || phase==20 || phase==26 then
    let g←takeDisj3364 f value
    let g←afterGuard3364 g
    let g←if phase==26 then do
      let x←takeDisj3364 g kind
      afterGuard3364 x
      else some g
    outTerms3364 7 g
  else outTerms3364 7 f

def checkOld3364(q p z side phase slot w v value kind:Nat)(expect:List Nat):Bool:=
  match extractOld3364 side phase slot w v value kind with
  | none=>false
  | some ts=>ts.map (PATerm.evalE (fun i=>if i=7 then p else if i=8 then q else if i=12 then z else 0))==expect

def checkOuter3364(q p phase side sign w v kind:Nat)(expect:List Nat):Bool:=
  let f:=if phase==3 then arrivalD3364 (2*side) w v else cleanupD3364 phase side sign w v
  let x:=if phase==3 then (takeDisj3364 f kind).bind afterGuard3364 else some f
  match x.bind (outTerms3364 7) with
  | none=>false
  | some ts=>ts.map (PATerm.evalE (fun i=>if i=7 then p else if i=8 then q else 0))==expect

-- Fixtures appended by native_inputs.py.
