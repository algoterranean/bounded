import PaperIVCompilerStep1091

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVVerifier1088 PNP.TM

inductive RawField where
  | state : U→RawField
  | head : Symbol→RawField
  | left : U→Option Symbol→RawField
  | right : U→Option Symbol→RawField
  deriving DecidableEq

def fieldToken {n B:Nat} : Field n B→RawField
  | .state i=>.state (u i.val)
  | .head a=>.head a
  | .left i a=>.left (u i.val) a
  | .right i a=>.right (u i.val) a

theorem fieldToken_inj {n B:Nat} (a b:Field n B) : fieldToken a=fieldToken b ↔ a=b := by
  cases a <;> cases b <;> simp [fieldToken,u_inj,Fin.ext_iff]

/-- Actual explicit field enumeration in unary token form. Counts n and
B are already tokens; lower/upper record boundaries use cons operations. -/
def rawFields (n B:U):List RawField :=
  (enumerate (()::()::n) []).map RawField.state++alphabet.map RawField.head++
  ((enumerate (()::B) []).flatMap (fun i=>optionalAlphabet.map (RawField.left i)))++
  ((enumerate (()::B) []).flatMap (fun i=>optionalAlphabet.map (RawField.right i)))

theorem rawFields_exact (n B:Nat):
    rawFields (u n) (u B)=(fields n B).map fieldToken := by
  change (enumerate (u (n+2)) (u 0)).map RawField.state++alphabet.map RawField.head++
    ((enumerate (u (B+1)) (u 0)).flatMap (fun i=>optionalAlphabet.map (RawField.left i)))++
    ((enumerate (u (B+1)) (u 0)).flatMap (fun i=>optionalAlphabet.map (RawField.right i)))=_
  rw [enumerate_exact,enumerate_exact]
  simp [fields,List.finRange,List.map_append,List.map_map,List.map_ofFn,List.map_flatMap,Function.comp_def,
    fieldToken,List.flatMap_def,List.map_flatten]
  all_goals rfl

def fieldRecordCells : RawField→Nat
  | .state i=>i.length+2
  | .head _=>2
  | .left i _ | .right i _=>i.length+3

def enumerateCost : U→U→Nat
  | [],_=>1
  | _::xs,i=>i.length+2+enumerateCost xs (()::i)

theorem enumerateCost_bound (n i:Nat):
    enumerateCost (u n) (u i)≤1+n*(n+i+2) := by
  induction n generalizing i with
  | zero=>simp [enumerateCost,u]
  | succ n ih=>
    have h:=ih (i+1)
    change (u i).length+2+enumerateCost (u n) (u (i+1))≤_
    simp only [u,List.length_replicate] at *
    nlinarith

/-- Measured construction budget: unary index copy scans followed by
finite fixed tag replication, five optional symbols per tape record. -/
def fieldListCost (n B:U):Nat :=
  enumerateCost (()::()::n) []+5*enumerateCost (()::B) []+
    5*enumerateCost (()::B) []+4+3*(n.length+2)+30*(B.length+1)+10

theorem fieldListCost_bound (n B:Nat):
    fieldListCost (u n) (u B)≤100*(n+B+4)^2 := by
  have h1:=enumerateCost_bound (n+2) 0
  have h2:=enumerateCost_bound (B+1) 0
  simp only [fieldListCost,show ∀ a:Nat,(u a).length=a from fun a=>by simp [u]]
  change enumerateCost (u (n+2)) (u 0)+5*enumerateCost (u (B+1)) (u 0)+
    5*enumerateCost (u (B+1)) (u 0)+4+3*(n+2)+30*(B+1)+10≤_
  nlinarith

end ATG.PaperIVCompiler1090
