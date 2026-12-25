import GuardedBoundEnumeration

set_option maxHeartbeats 2000000
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def decodeFull (n : Nat) : FullFormula :=
  if h0 : n.unpair.1=0 then .bounded (decodeBound n.unpair.2)
  else if h1 : n.unpair.1=1 then .falsum
  else if h2 : n.unpair.1=2 then .truth
  else if h3 : n.unpair.1=3 then .and (decodeFull n.unpair.2.unpair.1) (decodeFull n.unpair.2.unpair.2)
  else if h4 : n.unpair.1=4 then .or (decodeFull n.unpair.2.unpair.1) (decodeFull n.unpair.2.unpair.2)
  else if h5 : n.unpair.1=5 then .implies (decodeFull n.unpair.2.unpair.1) (decodeFull n.unpair.2.unpair.2)
  else if h6 : n.unpair.1=6 then .not (decodeFull n.unpair.2)
  else if h7 : n.unpair.1=7 then .allN (decodeFull n.unpair.2)
  else if h8 : n.unpair.1=8 then .someN (decodeFull n.unpair.2)
  else if h9 : n.unpair.1=9 then .allS (decodeFull n.unpair.2)
  else if h10 : n.unpair.1=10 then .someS (decodeFull n.unpair.2)
  else .truth
termination_by n
decreasing_by all_goals first | apply payload_lt; omega | apply child1_lt; omega | apply child2_lt; omega

theorem decodeFull_godel (p : FullFormula) : decodeFull (godelFull p)=p := by
  induction p <;> rw [decodeFull] <;> simp_all [godelFull,tag0,tag1,tag2,Nat.unpair_pair,decodeBound_godel]

def fullData (n : Nat) : SyntaxData :=
  (godelFull (decodeFull n),fullScopeBound (decodeFull n))

def fullFallback : SyntaxData := dataConst 2

theorem shiftedBound_zero (p : Formula) : shiftedBound 0 p=p := by
  have ht (t : NTerm) : renameTerm id (fun i=>i+0) t=t := by
    induction t <;> simp_all [renameTerm]
  induction p <;> simp_all [shiftedBound]

def fullStep (l : List SyntaxData) : SyntaxData :=
  let c:=l.length.unpair
  let a:=l.getD c.2.unpair.1 fullFallback
  let b:=l.getD c.2.unpair.2 fullFallback
  let ch:=l.getD c.2 fullFallback
  if c.1=0 then dataUnary 0 (boundData 0 c.2)
  else if c.1=1 then dataConst 1
  else if c.1=2 then dataConst 2
  else if c.1=3 then dataJoin 3 a b
  else if c.1=4 then dataJoin 4 a b
  else if c.1=5 then dataJoin 5 a b
  else if c.1=6 then dataUnary 6 ch
  else if c.1=7 then dataUnary 7 ch
  else if c.1=8 then dataUnary 8 ch
  else if c.1=9 then dataUnary 9 ch
  else if c.1=10 then dataUnary 10 ch
  else fullFallback

theorem fullStep_prim : Primrec fullStep := by
  have hc : Primrec (fun l : List SyntaxData=>l.length.unpair) := Primrec.unpair.comp Primrec.list_length
  have ht:=Primrec.fst.comp hc
  have hp:=Primrec.snd.comp hc
  have hch:=Primrec.unpair.comp hp
  have ha:=(Primrec.list_getD fullFallback).comp Primrec.id (Primrec.fst.comp hch)
  have hb:=(Primrec.list_getD fullFallback).comp Primrec.id (Primrec.snd.comp hch)
  have hm:=(Primrec.list_getD fullFallback).comp Primrec.id hp
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) ((dataUnary_prim 0).comp (boundData_prim.comp (Primrec.const 0) hp))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) ((dataJoin_prim 3).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) ((dataJoin_prim 4).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) ((dataJoin_prim 5).comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) ((dataUnary_prim 6).comp hm)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) ((dataUnary_prim 7).comp hm)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 8)) ((dataUnary_prim 8).comp hm)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 9)) ((dataUnary_prim 9).comp hm)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 10)) ((dataUnary_prim 10).comp hm)
      (Primrec.const fullFallback)))))))))))

theorem fullStep_exact (n : Nat) :
    fullStep ((List.range n).map fullData) = fullData n := by
  simp only [fullStep,List.length_map,List.length_range]
  rw [fullData,decodeFull]
  by_cases h0 : n.unpair.1=0
  · simp only [h0,if_pos,dif_pos]
    simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
  · simp only [h0,if_neg,dif_neg]
    by_cases h1 : n.unpair.1=1
    · simp only [h1,if_pos,dif_pos]
      simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
    · simp only [h1,if_neg,dif_neg]
      by_cases h2 : n.unpair.1=2
      · simp only [h2,if_pos,dif_pos]
        simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
      · simp only [h2,if_neg,dif_neg]
        by_cases h3 : n.unpair.1=3
        · simp only [h3,if_pos,dif_pos]
          rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
          simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
        · simp only [h3,if_neg,dif_neg]
          by_cases h4 : n.unpair.1=4
          · simp only [h4,if_pos,dif_pos]
            rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
            simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
          · simp only [h4,if_neg,dif_neg]
            by_cases h5 : n.unpair.1=5
            · simp only [h5,if_pos,dif_pos]
              rw [rangeMap_getD _ _ _ _ (child1_lt (by omega)),rangeMap_getD _ _ _ _ (child2_lt (by omega))]
              simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
            · simp only [h5,if_neg,dif_neg]
              by_cases h6 : n.unpair.1=6
              · simp only [h6,if_pos,dif_pos]
                rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
              · simp only [h6,if_neg,dif_neg]
                by_cases h7 : n.unpair.1=7
                · simp only [h7,if_pos,dif_pos]
                  rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                  simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
                · simp only [h7,if_neg,dif_neg]
                  by_cases h8 : n.unpair.1=8
                  · simp only [h8,if_pos,dif_pos]
                    rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                    simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
                  · simp only [h8,if_neg,dif_neg]
                    by_cases h9 : n.unpair.1=9
                    · simp only [h9,if_pos,dif_pos]
                      rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                      simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
                    · simp only [h9,if_neg,dif_neg]
                      by_cases h10 : n.unpair.1=10
                      · simp only [h10,if_pos,dif_pos]
                        rw [rangeMap_getD _ _ _ _ (payload_lt (by omega))]
                        simp [fullData,fullScopeBound,godelFull,boundData,shiftedBound_zero,dataConst,dataJoin,dataUnary]
                      · simp only [h10,if_neg,dif_neg]
                        simp [fullFallback,dataConst,godelFull,fullScopeBound]

theorem fullData_prim : Primrec fullData := by
  let f : Unit→Nat→SyntaxData := fun _ n=>fullData n
  have h : Primrec₂ f := by
    apply Primrec.nat_strong_rec f (g:=fun _ l=>some (fullStep l))
    · exact Primrec.option_some.comp (fullStep_prim.comp Primrec.snd)
    · intro u n
      simp [f,fullStep_exact]
  exact h.comp (Primrec.const ()) Primrec.id

#print axioms decodeFull_godel
#print axioms fullData_prim
end
end ATG.GuardedResourcePrograms
