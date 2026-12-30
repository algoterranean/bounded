import PaperIPrefixCNF
namespace Z2867
open ATG.PaperII PaperI.PrefixCNF

def WellDAG : Nat→List Gate→Prop
| _,[]=>True
| n,g::gs=>(∀i∈g.inputs,i<n)∧WellDAG (n+1) gs

def update (u:Nat→Bool)(n:Nat)(v:Bool):Nat→Bool:=fun j=>if j=n then v else u j

def evalDAG : Nat→(Nat→Bool)→List Gate→Nat→Bool
| _,u,[]=>u
| n,u,g::gs=>evalDAG (n+1) (update u n (g.value u)) gs

def gateCNF : Nat→List Gate→CNF
| _,[]=>[]
| n,g::gs=>g.clauses n++gateCNF (n+1) gs

theorem eval_preserve (n:Nat)(u:Nat→Bool)(gs:List Gate)(j:Nat)(hj:j<n):
    evalDAG n u gs j=u j:=by
  induction gs generalizing n u with
  | nil=>rfl
  | cons g gs ih=>
    rw [evalDAG,ih _ _ (by omega)]
    simp [update,show j≠n by omega]

theorem value_congr (g:Gate)(u v:Nat→Bool)(h:∀i∈g.inputs,u i=v i):
    g.value u=g.value v:=by
  cases g with
  | constant b=>rfl
  | copy x=>exact h x (by simp [Gate.inputs])
  | not x=>simp [Gate.value,h x (by simp [Gate.inputs])]
  | all xs=>
    simp [Gate.value]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun hu i hi=> (h i hi) ▸ hu i hi,fun hv i hi=>(h i hi).symm ▸ hv i hi⟩
  | any xs=>
    simp [Gate.value]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨i,hi,hu⟩;exact ⟨i,hi,(h i hi) ▸ hu⟩
    · rintro ⟨i,hi,hv⟩;exact ⟨i,hi,(h i hi).symm ▸ hv⟩

theorem eval_satisfies (n:Nat)(u:Nat→Bool)(gs:List Gate)(h:WellDAG n gs):
    CNFSat (evalDAG n u gs) (gateCNF n gs):=by
  induction gs generalizing n u with
  | nil=>simp [gateCNF,CNFSat]
  | cons g gs ih=>
    change (∀i∈g.inputs,i<n)∧WellDAG (n+1) gs at h
    rw [gateCNF,cnf_append,gate_clauses_exact,evalDAG]
    let v:=update u n (g.value u)
    refine ⟨?_,ih (n+1) v h.2⟩
    rw [eval_preserve (n+1) v gs n (by omega)]
    change v n=g.value (evalDAG (n+1) v gs)
    have hv:g.value (evalDAG (n+1) v gs)=g.value u:=by
      apply value_congr
      intro i hi
      have hlt:=h.1 i hi
      rw [eval_preserve (n+1) v gs i (by omega)]
      simp [v,update,show i≠n by omega]
    simp [v,update,hv]

theorem eval_fixed_of_sat (n:Nat)(a:Nat→Bool)(gs:List Gate)
    (h:CNFSat a (gateCNF n gs)):evalDAG n a gs=a:=by
  induction gs generalizing n a with
  | nil=>rfl
  | cons g gs ih=>
    rw [gateCNF,cnf_append,gate_clauses_exact] at h
    have hu:update a n (g.value a)=a:=by
      funext j;by_cases hj:j=n
      · subst j;simp [update,h.1]
      · simp [update,hj]
    rw [evalDAG,hu,ih _ _ h.2]

def rejectCNF (n:Nat)(gs:List Gate)(out:Nat):CNF:=
  gateCNF n gs++[[neg out]]

theorem reject_semantic (n:Nat)(gs:List Gate)(out:Nat)(h:WellDAG n gs):
    (∃ a:Nat→Bool,CNFSat a (rejectCNF n gs out)) ↔
      ∃u:Nat→Bool,evalDAG n u gs out=false:=by
  constructor
  · rintro ⟨a,ha⟩
    rw [rejectCNF,cnf_append] at ha
    refine ⟨a,?_⟩
    rw [eval_fixed_of_sat n a gs ha.1]
    exact (clause_neg a out).mp (ha.2 _ (by simp))
  · rintro ⟨u,hu⟩
    refine ⟨evalDAG n u gs,?_⟩
    rw [rejectCNF,cnf_append]
    refine ⟨eval_satisfies n u gs h,?_⟩
    intro c hc
    simp at hc
    subst c
    exact (clause_neg _ _).mpr hu

theorem reject_raw_exact (n:Nat)(gs:List Gate)(out:Nat)(h:WellDAG n gs):
    (∃ w:Word,RawParser.verify (encodeCNF (rejectCNF n gs out)) (PaperI.Native.mark w)=true) ↔
      ∃u:Nat→Bool,evalDAG n u gs out=false:=by
  rw [←native_sat_iff,reject_semantic _ _ _ h]

#print axioms eval_preserve
#print axioms value_congr
#print axioms eval_satisfies
#print axioms eval_fixed_of_sat
#print axioms reject_semantic
#print axioms reject_raw_exact
end Z2867
