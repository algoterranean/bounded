import Diagram
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470
namespace ATG.Root1487Proof
set_option linter.unusedSimpArgs false
abbrev Lit := Nat × Bool
def clauseExpr : List Lit → Expr
  | [] => .literal Fno
  | (i,positive)::rest =>
    if positive then .ifHead (.witness i) (.literal Ftaut) (clauseExpr rest)
    else .ifHead (.witness i) (clauseExpr rest) (.literal Ftaut)
def prior (xs:List Bool):List Reply:=xs.map (fun x=>choose Hyes Ftaut 2 1 [x,true])
def evalClause (xs:List Bool) : List Lit → Option Bool
  | [] => some false
  | (i,pos)::rest => do
     let x ← xs[i]?
     if x == pos then some true else evalClause xs rest

theorem physical_clause_expr (E:Bits) (xs:List Bool) (c:List Lit):
    Eval E (prior xs) (clauseExpr c) = (evalClause xs c).map (fun b=>if b then Ftaut else Fno) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨i,pos⟩
    have h : Eval E (prior xs) (.witness i) = (xs[i]?).map (fun x => [x,true]) := by
      simp only [Eval,prior,List.getElem?_map,Option.map_map]
      rfl
    simp only [prior,choose] at ih
    cases pos <;> cases hx:xs[i]? <;> simp [clauseExpr,evalClause,Eval,hx,prior,List.getElem?_map,choose,ih]
    all_goals cases ‹Bool› <;> simp_all
#print axioms physical_clause_expr
end ATG.Root1487Proof
