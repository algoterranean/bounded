import SearchShadowValue2463
namespace ATG.PaperII.X2464
open PaperI.Native Loader
open FairProducer (iterate)
open ATG.PaperII.SearchShadow2463

/-- Independent native search control table. State mode picks immediate
accept, early reject, cyclic timeout or finite accept; row fields depend
on all scanned input/work symbols. -/
def fixture (mode:Nat):Code:=
  ⟨4,(List.range (4*36)).map (fun j=>
    let s:=j/36
    let i:=j%36/9
    let a:=j%9/3
    let b:=j%3
    let dest:=if mode=0 then 4 else if mode=1 ∧ s=1 then 5 else
       if mode=2 then (s+1)%4 else s+1
    ⟨dest,[(a+i+1)%3,(b+s+1)%3,(i+s)%3,(a+s)%3,(b+i)%3,(s+i+a+b)%3]⟩)⟩

def words (n:Nat):List Bits:=
  match n with
  | 0=>[[]]
  | n+1=>let w:=words n; w++w.map (false::·)++w.map (true::·)

def inputWords:List Bits:=(words 3).eraseDups

def checkOne (mode:Nat)(F:Bits)(T:Nat):Bool:=
  let C:=fixture mode
  let D:=shadowCode C
  let runS:=iterate (step .search (some C) F) (initial .search (some C) T)
  let runD:=iterate (step .decision (some D) F) (initial .decision (some D) T)
  (List.range (T+1)).all (fun n=>decide (runD n=shadowConfig T (runS n))) &&
  (if (runS T).state=C.q then (runS T).output else []) ==
    (if (runD T).state=D.q then extractedOutput (runD T) else [])

def controls:List (Nat×Bits×Nat):=
  (List.range 4).flatMap fun mode=>inputWords.flatMap fun F=>(List.range 9).map (fun T=>(mode,F,T))

#eval controls.length
#eval controls.all (fun (m,F,T)=>checkOne m F T)
#eval (controls.map fun (_,_,T)=>T+1).sum
end ATG.PaperII.X2464
