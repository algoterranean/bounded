import GuardedTermEnumeration

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- Total bounded-formula decoder; terms use the independently verified
    term decoder and every ill-formed tag falls back to truth. -/
def decodeBound (n : Nat) : Formula :=
  if h0 : n.unpair.1=0 then .falsum
  else if h1 : n.unpair.1=1 then .truth
  else if h2 : n.unpair.1=2 then .eq (decodeTerm n.unpair.2.unpair.1) (decodeTerm n.unpair.2.unpair.2)
  else if h3 : n.unpair.1=3 then .strEq n.unpair.2.unpair.1 n.unpair.2.unpair.2
  else if h4 : n.unpair.1=4 then .le (decodeTerm n.unpair.2.unpair.1) (decodeTerm n.unpair.2.unpair.2)
  else if h5 : n.unpair.1=5 then .bit (decodeTerm n.unpair.2.unpair.1) n.unpair.2.unpair.2
  else if h6 : n.unpair.1=6 then .not (decodeBound n.unpair.2)
  else if h7 : n.unpair.1=7 then .and (decodeBound n.unpair.2.unpair.1) (decodeBound n.unpair.2.unpair.2)
  else if h8 : n.unpair.1=8 then .or (decodeBound n.unpair.2.unpair.1) (decodeBound n.unpair.2.unpair.2)
  else if h9 : n.unpair.1=9 then .implies (decodeBound n.unpair.2.unpair.1) (decodeBound n.unpair.2.unpair.2)
  else if h10 : n.unpair.1=10 then .allLE (decodeTerm n.unpair.2.unpair.1) (decodeBound n.unpair.2.unpair.2)
  else if h11 : n.unpair.1=11 then .someLE (decodeTerm n.unpair.2.unpair.1) (decodeBound n.unpair.2.unpair.2)
  else .truth
termination_by n
decreasing_by all_goals first | apply payload_lt; omega | apply child1_lt; omega | apply child2_lt; omega

theorem decodeBound_godel (p : Formula) : decodeBound (godelBound p)=p := by
  induction p <;>
    rw [decodeBound] <;> simp_all [godelBound,tag0,tag1,tag2,Nat.unpair_pair,decodeTerm_godel]

/-- Substituting just the string indices leaves every number index
    unchanged under bounded number binders. -/
theorem liftNN_var : liftNN NTerm.var=NTerm.var := by
  funext n
  cases n <;> rfl

theorem subTerm_var_string (s : Nat→Nat) (t : NTerm) :
    subTerm NTerm.var s t=renameTerm id s t := by
  induction t <;> simp_all [subTerm,renameTerm]

def shiftedBound (r : Nat) : Formula → Formula
  | .falsum=>.falsum
  | .truth=>.truth
  | .eq a b=>.eq (renameTerm id (fun i=>i+r) a) (renameTerm id (fun i=>i+r) b)
  | .strEq a b=>.strEq (a+r) (b+r)
  | .le a b=>.le (renameTerm id (fun i=>i+r) a) (renameTerm id (fun i=>i+r) b)
  | .bit a b=>.bit (renameTerm id (fun i=>i+r) a) (b+r)
  | .not p=>.not (shiftedBound r p)
  | .and p q=>.and (shiftedBound r p) (shiftedBound r q)
  | .or p q=>.or (shiftedBound r p) (shiftedBound r q)
  | .implies p q=>.implies (shiftedBound r p) (shiftedBound r q)
  | .allLE a p=>.allLE (renameTerm id (fun i=>i+r) a) (shiftedBound r p)
  | .someLE a p=>.someLE (renameTerm id (fun i=>i+r) a) (shiftedBound r p)

theorem shiftedBound_exact (r : Nat) (p : Formula) :
    shiftedBound r p=subBound NTerm.var (fun i=>i+r) p := by
  induction p <;> simp_all [shiftedBound,subBound,liftNN_var,subTerm_var_string]

def boundData (r n : Nat) : SyntaxData :=
  let p:=shiftedBound r (decodeBound n)
  (godelBound p,boundedScopeBound p)

def boundFallback : SyntaxData := dataConst 1
def dataIndex (k : Nat) : SyntaxData := (k,k+1)
def dataUnary (j : Nat) (a : SyntaxData) : SyntaxData := (tag1 j a.1,a.2)

theorem dataIndex_prim : Primrec dataIndex := Primrec.id.pair Primrec.succ
theorem dataUnary_prim (j : Nat) : Primrec (dataUnary j) :=
  ((tag1_prim j).comp Primrec.fst).pair Primrec.snd

def boundStep (r : Nat) (l : List SyntaxData) : SyntaxData :=
  let c:=l.length.unpair
  let a:=l.getD c.2.unpair.1 boundFallback
  let b:=l.getD c.2.unpair.2 boundFallback
  let u:=termData (0,r) c.2.unpair.1
  let v:=termData (0,r) c.2.unpair.2
  let i:=dataIndex (c.2.unpair.1+r)
  let j:=dataIndex (c.2.unpair.2+r)
  if c.1=0 then dataConst 0
  else if c.1=1 then dataConst 1
  else if c.1=2 then dataJoin 2 u v
  else if c.1=3 then dataJoin 3 i j
  else if c.1=4 then dataJoin 4 u v
  else if c.1=5 then dataJoin 5 u j
  else if c.1=6 then dataUnary 6 (l.getD c.2 boundFallback)
  else if c.1=7 then dataJoin 7 a b
  else if c.1=8 then dataJoin 8 a b
  else if c.1=9 then dataJoin 9 a b
  else if c.1=10 then dataJoin 10 u b
  else if c.1=11 then dataJoin 11 u b
  else boundFallback

theorem boundStep_prim : Primrec₂ boundStep := by
  let U := Nat×List SyntaxData
  have hl : Primrec (fun z : U=>z.2) := Primrec.snd
  have hr : Primrec (fun z : U=>z.1) := Primrec.fst
  have hc : Primrec (fun z : U=>z.2.length.unpair) := Primrec.unpair.comp (Primrec.list_length.comp hl)
  have ht := Primrec.fst.comp hc
  have hp := Primrec.snd.comp hc
  have hch := Primrec.unpair.comp hp
  have h1 := Primrec.fst.comp hch
  have h2 := Primrec.snd.comp hch
  have ha := (Primrec.list_getD boundFallback).comp hl h1
  have hb := (Primrec.list_getD boundFallback).comp hl h2
  have hm := (Primrec.list_getD boundFallback).comp hl hp
  have harg := (Primrec.const 0).pair hr
  have hu := termData_prim.comp harg h1
  have hv := termData_prim.comp harg h2
  have hi := dataIndex_prim.comp (Primrec.nat_add.comp h1 hr)
  have hj := dataIndex_prim.comp (Primrec.nat_add.comp h2 hr)
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) ((dataJoin_prim 2).comp hu hv)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) ((dataJoin_prim 3).comp hi hj)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) ((dataJoin_prim 4).comp hu hv)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) ((dataJoin_prim 5).comp hu hj)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) ((dataUnary_prim 6).comp hm)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) ((dataJoin_prim 7).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 8)) ((dataJoin_prim 8).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 9)) ((dataJoin_prim 9).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 10)) ((dataJoin_prim 10).comp hu hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 11)) ((dataJoin_prim 11).comp hu hb)
      (Primrec.const boundFallback))))))))))))

theorem boundStep_exact (r n : Nat) :
    boundStep r ((List.range n).map (boundData r)) = boundData r n := by
  simp only [boundStep,List.length_map,List.length_range]
  rw [boundData,decodeBound]
  by_cases h0 : n.unpair.1=0
  · simp only [h0,if_pos,dif_pos]
    simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
  · simp only [h0,if_neg,dif_neg]
    by_cases h1 : n.unpair.1=1
    · simp only [h1,if_pos,dif_pos]
      simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
    · simp only [h1,if_neg,dif_neg]
      by_cases h2 : n.unpair.1=2
      · simp only [h2,if_pos,dif_pos]
        simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
      · simp only [h2,if_neg,dif_neg]
        by_cases h3 : n.unpair.1=3
        · simp only [h3,if_pos,dif_pos]
          simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
        · simp only [h3,if_neg,dif_neg]
          by_cases h4 : n.unpair.1=4
          · simp only [h4,if_pos,dif_pos]
            simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
          · simp only [h4,if_neg,dif_neg]
            by_cases h5 : n.unpair.1=5
            · simp only [h5,if_pos,dif_pos]
              simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
            · simp only [h5,if_neg,dif_neg]
              by_cases h6 : n.unpair.1=6
              · simp only [h6,if_pos,dif_pos]
                rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
              · simp only [h6,if_neg,dif_neg]
                by_cases h7 : n.unpair.1=7
                · simp only [h7,if_pos,dif_pos]
                  rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                  simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
                · simp only [h7,if_neg,dif_neg]
                  by_cases h8 : n.unpair.1=8
                  · simp only [h8,if_pos,dif_pos]
                    rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                    simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
                  · simp only [h8,if_neg,dif_neg]
                    by_cases h9 : n.unpair.1=9
                    · simp only [h9,if_pos,dif_pos]
                      rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                      simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
                    · simp only [h9,if_neg,dif_neg]
                      by_cases h10 : n.unpair.1=10
                      · simp only [h10,if_pos,dif_pos]
                        rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                        simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
                      · simp only [h10,if_neg,dif_neg]
                        by_cases h11 : n.unpair.1=11
                        · simp only [h11,if_pos,dif_pos]
                          rw [rangeMap_getD _ _ _ _ (child2_lt (by omega))]
                          simp [dataConst,dataJoin,dataIndex,dataUnary,termData,boundData,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl
                        · simp only [h11,if_neg,dif_neg]
                          simp [boundFallback,dataConst,shiftedBound,godelBound,boundedScopeBound,id] <;> constructor <;> rfl


theorem boundData_prim : Primrec₂ boundData := by
  apply Primrec.nat_strong_rec boundData (g:=fun r l=>some (boundStep r l))
  · exact Primrec.option_some.comp boundStep_prim
  · intro r n
    simp [boundStep_exact]

#print axioms decodeBound_godel
#print axioms shiftedBound_exact
#print axioms boundStep_exact
#print axioms boundData_prim
end
end ATG.GuardedResourcePrograms
