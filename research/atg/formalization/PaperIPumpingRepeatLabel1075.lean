import PaperIPumpingLargerFields1075

/-! Actual one-hot q+1 by q label table for the supplied path and PHP
selection of an actual repeated variable. No external sequence selection. -/
namespace ATG.PaperIPumpingRepeatLabel1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATGPaperIIICNBarePow

def labelFormula : Formula :=
  (existsN (free 3) fun j=>and (lt j (free 3))
    (and (atRow (free 3) (add (free 2) (free 0)) j 1)
      (and (le (free 1) (free 4)) (bit (pairE (pairE j (numeral 0)) (free 1)) 0)))) 0

def labelEnv (M : Model) (t N C : M.Num) : NEnv M :=
  push t (push N (fun _=>C))

def labelStr (M : Model) (P H : M.Str) : SEnv M := fun i=>if i=0 then P else H

theorem label_formula_exact (M : Model) (t N C i a : M.Num) (P H : M.Str) :
    Eval M (rectEnv i a (labelEnv M t N C)) (labelStr M P H) labelFormula  ↔ 
      ∃ j,strict M j N ∧ row M N (M.add t i) j H ∧ Label M C P j a := by
  simp only [labelFormula,existsN,PaperI.NativeFormula.and,lt,atRow,addr,row,add,free,Label,
    Field,pbit,idxM,pairE,pairT_model,numeral,evalNatTerm_generic,nv,le,bit,
    Eval,evalTerm,push,rectEnv,labelEnv,labelStr,if_pos,if_false,Nat.one_ne_zero,strict]
  constructor
  · rintro ⟨j,_,hj,hrow,hlabel⟩
    exact ⟨j,hj,hrow,hlabel⟩
  · rintro ⟨j,hj,hrow,hlabel⟩
    exact ⟨j,hj.1,hj,hrow,hlabel⟩

theorem repeat_label_table (M : Model) (HV : Satisfies M V0.Axiom) (S : SEnv M)
    (q n N t h root : M.Num) (P W T B D H : M.Str)
    (HC : Check M q n N P W T B)
    (HR : RunI M N root h D D H (fun _=>False))
    (htq : M.le (M.add t q) h) :
    ∃ Z : M.Str, M.le (M.length Z) (M.mul (suc M q) q) ∧
      (∀ i,M.le i q → OneHot M q i Z) ∧
      ∀ i a,M.le i q → strict M a q → 
        (row M q i a Z ↔ 
          ∃ j,strict M j N ∧ row M N (M.add t i) j H ∧ Label M (capM M q n N) P j a) := by
  let F:=basic_facts M HV S
  obtain ⟨Z,hZ,hRect⟩:=rect_emit F HV S (suc M q) q (labelEnv M t N (capM M q n N)) (labelStr M P H) labelFormula
  have he (i a : M.Num) (hi : M.le i q) (ha : strict M a q) :
      row M q i a Z ↔ ∃ j,strict M j N ∧ row M N (M.add t i) j H ∧ Label M (capM M q n N) P j a :=
    (hRect _ _ ((F.B11 _ _).mp hi) ha).trans (label_formula_exact M t N _ i a P H)
  refine ⟨Z,hZ,?_,he⟩
  intro i hi
  have hti : M.le (M.add t i) h := le_trans F HV S _ _ _
    (add_le_add_left F HV S _ _ _ hi) htq
  obtain ⟨j,hj,hrow,hunique⟩ := HR.2.2.1 (M.add t i) hti
  obtain ⟨a,ha,hlabel⟩ := label_exists F HV S HC hj
  refine ⟨a,ha,(he i a hi ha).mpr ⟨j,hj,hrow,hlabel⟩,?_⟩
  intro a' ha' hrow'
  obtain ⟨j',hj',hrowj',hLabel'⟩ := (he i a' hi ha').mp hrow'
  have hEq := hunique j' hj' hrowj'
  subst j'
  exact field_unique' F HV S HC hj 0 (by decide) hLabel' hlabel

theorem repeat_label_select (M : Model) (HV : Satisfies M V0.Axiom) (S : SEnv M)
    (q n N t h root : M.Num) (P W T B D H : M.Str)
    (HC : Check M q n N P W T B)
    (HR : RunI M N root h D D H (fun _=>False))
    (htq : M.le (M.add t q) h)
    (HP : PHP M)
    (hIncrease : ∀ i j u v,M.le i q → M.le j q → strict M i j → strict M u N → strict M v N → 
      row M N (M.add t i) u H → row M N (M.add t j) v H → strict M u v) :
    ∃ i j u v a, M.le i q ∧ M.le j q ∧ strict M i j ∧ strict M u N ∧ strict M v N ∧
      strict M u v ∧ strict M a q ∧ row M N (M.add t i) u H ∧ row M N (M.add t j) v H ∧
      Label M (capM M q n N) P u a ∧ Label M (capM M q n N) P v a := by
  obtain ⟨Z,_,hhot,h⟩ := repeat_label_table M HV S q n N t h root P W T B D H HC HR htq
  obtain ⟨i,j,a,hi,hj,hij,ha,hI,hJ⟩ := HP q Z hhot
  obtain ⟨u,hu,hU,hLu⟩ := (h i a hi ha).mp hI
  obtain ⟨v,hv,hV,hLv⟩ := (h j a hj ha).mp hJ
  exact ⟨i,j,u,v,a,hi,hj,hij,hu,hv,hIncrease i j u v hi hj hij hu hv hU hV,ha,hU,hV,hLu,hLv⟩

#print axioms label_formula_exact
#print axioms repeat_label_table
#print axioms repeat_label_select
end ATG.PaperIPumpingRepeatLabel1075
