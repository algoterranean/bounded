import PaperIITypedNativeTotal
/-! Full literal CN surface formula satisfaction on the source
representative families, with unrestricted quantified variables
retaining genuinely represented canonical words or unary numbers. -/
namespace ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVLanguage
noncomputable section
abbrev Bits := PaperI.Native.Bits

abbrev REnv (U : Large Bits) (g : Nat→Routine) {k : Nat} (ctx : Fin k→Ty) :=
  (j : Fin k)→TRep U g (ctx j)

def qen {U : Large Bits} {g : Nat→Routine} {k : Nat} {ctx : Fin k→Ty} (r : REnv U g ctx) :
    (j : Fin k)→TCar U g (ctx j) := fun j=>qrep (r j).1 (r j).2

def rpush {U : Large Bits} {g : Nat→Routine} {k : Nat} {ctx : Fin k→Ty} (s : Ty)
    (a : TRep U g s) (r : REnv U g ctx) : REnv U g (PushCtx s ctx) :=
  fun j=>Fin.cases (motive:=fun j=>TRep U g (PushCtx s ctx j)) a r j

theorem push_coord {U : Large Bits} {g : Nat→Routine} (cl : CNClosed U g)
    {k : Nat} {ctx : Fin k→Ty} (s : Ty) (a : TRep U g s) (r : REnv U g ctx) :
    qen (rpush s a r)=push (model U g cl) s (qrep a.1 a.2) (qen r) := by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j <;> rfl

def Coord (U : Large Bits) (g : Nat→Routine) : {k : Nat}→{ctx : Fin k→Ty}→CNFormula ctx→REnv U g ctx→Prop
  | _,_,.top,_=>True
  | _,_,.bot,_=>False
  | _,_,.equal a b,r=>U.mem (fun x=>satisfies (fun j=>(r j).1 x) (realizeMatrix (.equal a b)))
  | _,_,.le a b,r=>U.mem (fun x=>satisfies (fun j=>(r j).1 x) (realizeMatrix (.le a b)))
  | _,_,.bit a b,r=>U.mem (fun x=>satisfies (fun j=>(r j).1 x) (realizeMatrix (.bit a b)))
  | _,_,.neg a,r=>¬Coord U g a r
  | _,_,.and a b,r=>Coord U g a r ∧ Coord U g b r
  | _,_,.or a b,r=>Coord U g a r ∨ Coord U g b r
  | _,_,.all s a,r=>∀ v:TRep U g s,Coord U g a (rpush s v r)
  | _,_,.ex s a,r=>∃ v:TRep U g s,Coord U g a (rpush s v r)

theorem atom_coord (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    {k : Nat} {ctx : Fin k→Ty} (p : CMatrix k ctx) (r : REnv U g ctx) :
    cnSat (model U g cl) (qen r) (fromMatrix p) ↔
      U.mem (fun x=>satisfies (fun j=>(r j).1 x) (realizeMatrix p)) :=
  (fromMatrix_correct _ _ p).trans
    (matrix_coord U g cl (realizeMatrix p) (formed_matrix_closed U g cl p) _ (fun j=>(r j).2))

theorem coord_exact (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    {k : Nat} {ctx : Fin k→Ty} (p : CNFormula ctx) (r : REnv U g ctx) :
    cnSat (model U g cl) (qen r) p ↔ Coord U g p r := by
  induction p with
  | top=> exact ⟨fun _=>trivial,fun _=>cn_top _ _⟩
  | bot=> exact ⟨cn_bot _ _,False.elim⟩
  | equal a b=>exact atom_coord U g cl (.equal a b) r
  | le a b=>exact atom_coord U g cl (.le a b) r
  | bit a b=>exact atom_coord U g cl (.bit a b) r
  | neg a ha=>
    rw [cn_neg,ha]; rfl
  | and a b ha hb=>
    rw [cn_and,ha,hb]; rfl
  | or a b ha hb=>
    rw [cn_or,ha,hb]; rfl
  | all s a ih=>
    rw [cn_all]
    change (∀ y : TCar U g s,_) ↔ ∀ v:TRep U g s,Coord U g a (rpush s v r)
    constructor
    · intro h v
      apply (ih (rpush s v r)).mp
      rw [push_coord cl]
      exact h (qrep v.1 v.2)
    · intro h y
      have hy:cnSat (model U g cl) (qen (rpush s (chooseRep y) r)) a:=
        (ih (rpush s (chooseRep y) r)).mpr (h (chooseRep y))
      rw [push_coord cl,chooseRep_eq] at hy
      exact hy
  | ex s a ih=>
    rw [cn_ex]
    change (∃ y : TCar U g s,_) ↔ ∃ v:TRep U g s,Coord U g a (rpush s v r)
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨chooseRep y,(ih (rpush s (chooseRep y) r)).mp ?_⟩
      rw [push_coord cl,chooseRep_eq]
      exact hy
    · rintro ⟨v,hv⟩
      refine ⟨qrep v.1 v.2,?_⟩
      have hh:=(ih (rpush s v r)).mpr hv
      rw [push_coord cl] at hh
      exact hh

#print axioms push_coord
#print axioms atom_coord
#print axioms coord_exact
end
end ATG.PaperII.LiteralFormulaCoord
