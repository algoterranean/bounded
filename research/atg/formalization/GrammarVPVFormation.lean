import GrammarVPVLK

/-! Inductive CN 8.1 formation codes, with no opaque bounded-operation
constructor. Every function code is built from previously formed finite
codes, and each open formula refers only to such formed codes. -/
namespace ATG.GrammarVPVFormation
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVLanguage ATG.GrammarVPVBase ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVTheory
noncomputable section

mutual
inductive Code : (k : Nat)→(Fin k→Ty)→Ty→Type where
  | zero : Code 0 (fun _=>Ty.num) Ty.num
  | one : Code 0 (fun _=>Ty.num) Ty.num
  | plus : Code 2 (fun _=>Ty.num) Ty.num
  | times : Code 2 (fun _=>Ty.num) Ty.num
  | len : Code 1 (fun _=>Ty.str) Ty.num
  | pd : Code 1 (fun _=>Ty.num) Ty.num
  | fSE : Code 2 (fun _=>Ty.str) Ty.num
  | comp {k : Nat} {arg : Fin k→Ty} (p : CMatrix (k+1) (prepend arg)) (t : Base arg) :
      Code k arg Ty.str
  | mini {k : Nat} {arg : Fin k→Ty} (p : CMatrix (k+1) (prepend arg)) (t : Base arg) :
      Code k arg Ty.num
  | recursion {k : Nat} {arg : Fin k→Ty} (g : Code k arg Ty.str)
      (h : Code (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) :
      Code (k+1) (prepend arg) Ty.str
inductive CTerm : (k : Nat)→(Fin k→Ty)→Ty→Type where
  | var {k : Nat} {ctx : Fin k→Ty} (j : Fin k) : CTerm k ctx (ctx j)
  | app {k n : Nat} {ctx : Fin k→Ty} {arg : Fin n→Ty} {s : Ty}
      (f : Code n arg s) (t : (j : Fin n)→CTerm k ctx (arg j)) : CTerm k ctx s
inductive CMatrix : (k : Nat)→(Fin k→Ty)→Type where
  | falsum {k : Nat} {ctx : Fin k→Ty} : CMatrix k ctx
  | equal {k : Nat} {ctx : Fin k→Ty} {s : Ty} (a b : CTerm k ctx s) : CMatrix k ctx
  | le {k : Nat} {ctx : Fin k→Ty} (a b : CTerm k ctx Ty.num) : CMatrix k ctx
  | bit {k : Nat} {ctx : Fin k→Ty} (a : CTerm k ctx Ty.num) (b : CTerm k ctx Ty.str) : CMatrix k ctx
  | impl {k : Nat} {ctx : Fin k→Ty} (a b : CMatrix k ctx) : CMatrix k ctx
end

mutual
def realizeCode : {k : Nat}→{arg : Fin k→Ty}→{s : Ty}→Code k arg s→Op k arg s
  | _,_,_,.zero=>bconst 0 0 (fun _=>Ty.num)
  | _,_,_,.one=>bconst 1 0 (fun _=>Ty.num)
  | _,_,_,.plus=>addOp
  | _,_,_,.times=>mulOp
  | _,_,_,.len=>lengthOp
  | _,_,_,.pd=>GrammarVPVSchemes.pd
  | _,_,_,.fSE=>GrammarVPVSchemes.fSE
  | _,_,_,.comp p t=>comp (predicate (realizeMatrix p)) t.op
  | _,_,_,.mini p t=>boundedMin (predicate (realizeMatrix p)) t.op
  | _,_,_,.recursion g h t=>actualRec (realizeCode g) (realizeCode h) t
def realizeTerm : {k : Nat}→{ctx : Fin k→Ty}→{s : Ty}→CTerm k ctx s→Term ctx s
  | _,_,_,@CTerm.var k ctx j=>.var j
  | _,_,_,CTerm.app f t=>.app (realizeCode f) (fun j=>realizeTerm (t j))
def realizeMatrix : {k : Nat}→{ctx : Fin k→Ty}→CMatrix k ctx→Matrix ctx
  | _,_,CMatrix.falsum=>.falsum
  | _,_,CMatrix.equal a b=>.equal (realizeTerm a) (realizeTerm b)
  | _,_,CMatrix.le a b=>leM (realizeTerm a) (realizeTerm b)
  | _,_,CMatrix.bit a b=>bitM (realizeTerm a) (realizeTerm b)
  | _,_,CMatrix.impl a b=>.impl (realizeMatrix a) (realizeMatrix b)
end

/-- The literal defining axiom(s) of each newly introduced formed symbol,
before adding its already formed dependencies. -/
def ownAxioms : {k : Nat}→{arg : Fin k→Ty}→{s : Ty}→Code k arg s→List Universal
  | _,_,_,.zero=>[]
  | _,_,_,.one=>[]
  | _,_,_,.plus=>[]
  | _,_,_,.times=>[]
  | _,_,_,.len=>[]
  | _,_,_,.pd=>[⟨4,Ctx,B12a⟩,⟨4,Ctx,B12b⟩]
  | _,_,_,.fSE=>[⟨4,Ctx,FSE⟩,⟨4,Ctx,SE⟩]
  | k,arg,_,.comp p t=>[⟨k+1,prepend arg,A537 (realizeMatrix p) t⟩]
  | k,arg,_,.mini p t=>[⟨k+1,prepend arg,A538 (realizeMatrix p) t⟩]
  | _,_,_,@Code.recursion k arg g h t=>
      [⟨k+1,prepend arg,recZero (realizeCode g) (realizeCode h) t⟩,
       ⟨k+1,prepend arg,recStep (realizeCode g) (realizeCode h) t⟩]

theorem ownAxiom_member {k : Nat} {arg : Fin k→Ty} {s : Ty} (c : Code k arg s)
    (a : Universal) (ha : a∈ownAxioms c) : a∈VPVExpanded := by
  cases c with
  | zero=>simp [ownAxioms] at ha
  | one=>simp [ownAxioms] at ha
  | plus=>simp [ownAxioms] at ha
  | times=>simp [ownAxioms] at ha
  | len=>simp [ownAxioms] at ha
  | pd=>
    simp only [ownAxioms,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl <;> exact Axiom.basicOf _ (by simp [basic])
  | fSE=>
    simp only [ownAxioms,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl <;> exact Axiom.basicOf _ (by simp [basic])
  | comp p t=>
    have he := List.mem_singleton.mp ha
    rw [he]
    exact Axiom.comprehension _ _
  | mini p t=>
    have he := List.mem_singleton.mp ha
    rw [he]
    exact Axiom.minimization _ _
  | recursion g h t=>
    simp only [ownAxioms,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl
    · exact Axiom.recursionBase _ _ _
    · exact Axiom.recursionStep _ _ _

/-- Actual code-generated theory: the fixed base family, and the defining
axioms of every finite genuine code. Formation recursion is intrinsic in
Code/CTerm/CMatrix, not entrusted to a prebounded operation leaf. -/
inductive CodedAxiom : Universal→Prop where
  | base (p : Matrix Ctx) (hp : p∈basic) : CodedAxiom ⟨4,Ctx,p⟩
  | formed {k : Nat} {arg : Fin k→Ty} {s : Ty} (c : Code k arg s)
      (a : Universal) (ha : a∈ownAxioms c) : CodedAxiom a

def CodedVPV : Set Universal := {a | CodedAxiom a}
theorem coded_subset : CodedVPV⊆VPVExpanded := by
  intro a ha
  cases ha with
  | base p hp=>exact Axiom.basicOf p hp
  | formed c a h=>exact ownAxiom_member c a h

theorem coded_std : ModelsStd CodedVPV := fun a ha=>expanded_models_std a (coded_subset ha)
theorem coded_cut : ModelsCut CodedVPV := fun a ha=>expanded_models_cut a (coded_subset ha)

theorem coded_models_std : GrammarVPVProofSemantics.Models GrammarVPVProofSemantics.Std CodedVPV :=
  fun a ha x=>GrammarVPVProofSemantics.std_models a (coded_subset ha) x

theorem coded_models_cut : GrammarVPVProofSemantics.Models GrammarVPVProofSemantics.Cut CodedVPV :=
  fun a ha x=>GrammarVPVProofSemantics.cut_models a (coded_subset ha) x

#print axioms ownAxiom_member
#print axioms coded_subset
#print axioms coded_std
#print axioms coded_cut
#print axioms coded_models_std
#print axioms coded_models_cut
end
end ATG.GrammarVPVFormation
