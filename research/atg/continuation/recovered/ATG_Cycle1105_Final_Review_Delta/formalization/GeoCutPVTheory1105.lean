import GeoCutPVModelMinimum1104

/-! Closed-theory interface for the exact geometric local-optimum theorem.
The native theory contains only the existing arithmetic axiom family and
three explicit ordinary-induction sub-schemes. There is no new correctness
axiom, standard-truth predicate, or minimum axiom. -/
namespace ATG.GeoCutPVTheory1105
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction ATG.BinaryPVGrammarIndependence
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelMinimum1104 ATG.GeoCutPVSentence1099
noncomputable section
set_option maxHeartbeats 2000000

inductive NativeGeomAx : Form 0→Prop
  | arithmetic {n:Nat}(p:Form n)(hp:Ax p):NativeGeomAx (closeAll p)
  | openInd {n:Nat}(p:OpenFormula (n+1)):NativeGeomAx (closeAll (ordinaryIND (.openF p)))
  | existsInd {n:Nat}(b:Term (n+1))(p:OpenFormula (n+2)):NativeGeomAx (closeAll (ordinaryIND (.someLE b (.openF p))))
  | forallInd {n:Nat}(b:Term (n+1))(p:OpenFormula (n+2)):NativeGeomAx (closeAll (ordinaryIND (.allLE b (.openF p))))

def NativeGeomModel (M:Structure):Prop:=∀ p,NativeGeomAx p→Holds M Fin.elim0 p

theorem closeAll_openM (M:Structure): {n:Nat}→(p:Form n)→Holds M Fin.elim0 (closeAll p)→
    ∀ x:Env M n,Holds M x p
  | 0,p,h,x=>by
    have he:x=Fin.elim0:=by funext j;exact Fin.elim0 j
    rw [he];exact h
  | n+1,p,h,x=>by
    have hx:extend (x 0) (fun j=>x j.succ)=x:=by funext j;cases j using Fin.cases <;>rfl
    have H:=closeAll_openM M (.all p) h (fun j=>x j.succ)
    change ∀ y,Holds M (extend y (fun j=>x j.succ)) p at H
    have HH:=H (x 0)
    rwa [hx] at HH

theorem native_models_iff (M:Structure):NativeGeomModel M↔AxModel M∧OpenINDModel M∧OneBlockINDModel M:=by
  constructor
  · intro H
    refine ⟨?_,?_,?_,?_⟩
    · intro n p hp x;exact closeAll_openM M p (H _ (.arithmetic p hp)) x
    · intro n p x;exact closeAll_openM M _ (H _ (.openInd p)) x
    · intro n b p x;exact closeAll_openM M _ (H _ (.existsInd b p)) x
    · intro n b p x;exact closeAll_openM M _ (H _ (.forallInd b p)) x
  · rintro ⟨h,hi,hb⟩ p hp
    cases hp with
    | arithmetic p hax=>exact closeAll_true M p (h p hax)
    | openInd p=>exact closeAll_true M _ (hi p)
    | existsInd b p=>exact closeAll_true M _ (hb.1 b p)
    | forallInd b p=>exact closeAll_true M _ (hb.2 b p)

theorem native_geometry_consequence (M:Structure)(H:NativeGeomModel M):Holds M Fin.elim0 cutStatement:=by
  obtain ⟨h,hi,hb⟩:=(native_models_iff M).mp H
  exact cutStatement_internalM M h hi hb

theorem native_standard_model : NativeGeomModel standardStructure:=by
  apply (native_models_iff standardStructure).mpr
  exact ⟨fun p h=>standard_axioms p h,fun p x=>ordinary_standard (.openF p) x,
    fun b p x=>ordinary_standard (.someLE b (.openF p)) x,
    fun b p x=>ordinary_standard (.allLE b (.openF p)) x⟩

theorem native_cut_model : NativeGeomModel cutStructure:=by
  apply (native_models_iff cutStructure).mpr
  exact ⟨fun p h=>cut_axioms p h,fun p x=>ordinary_cut (.openF p) x,
    fun b p x=>ordinary_cut (.someLE b (.openF p)) x,
    fun b p x=>ordinary_cut (.allLE b (.openF p)) x⟩

theorem native_cut_geometry : Holds cutStructure Fin.elim0 cutStatement:=
  native_geometry_consequence cutStructure native_cut_model

#print axioms native_models_iff
#print axioms native_geometry_consequence
#print axioms native_standard_model
#print axioms native_cut_geometry
end
end ATG.GeoCutPVTheory1105
