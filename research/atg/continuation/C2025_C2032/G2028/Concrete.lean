import ObjectPullback
namespace ATG.G2028
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def FWBase : List (List Lit) := [[(3,false),(3,true)],[(1,false)],[(4,false),(3,true)],[(3,false),(4,true)],[(5,false),(3,true)],[(3,false),(5,true)],[(6,false),(3,true)],[(3,false),(6,true)],[(7,false),(1,true)],[(1,false),(7,true)],[(8,false),(4,false)],[(4,true),(8,true)],[(9,false),(5,true)],[(9,false),(8,true)],[(8,false),(5,false),(9,true)],[(10,false),(6,false)],[(10,false),(9,true)],[(9,false),(6,true),(10,true)],[(11,false),(7,true)],[(7,false),(11,true)]]
def FWLines : List (List Lit) := [[(3,false),(3,true)],[(1,false)],[(4,false),(3,true)],[(3,false),(4,true)],[(5,false),(3,true)],[(3,false),(5,true)],[(6,false),(3,true)],[(3,false),(6,true)],[(7,false),(1,true)],[(1,false),(7,true)],[(8,false),(4,false)],[(4,true),(8,true)],[(9,false),(5,true)],[(9,false),(8,true)],[(8,false),(5,false),(9,true)],[(10,false),(6,false)],[(10,false),(9,true)],[(9,false),(6,true),(10,true)],[(11,false),(7,true)],[(7,false),(11,true)],[(3,false),(4,true)],[(5,false),(4,true)],[(5,false),(4,true),(6,true)],[(9,false),(4,false)],[(10,false),(4,false)],[(10,false),(5,false),(6,true)],[(10,false),(5,true)],[(10,false),(6,true)],[(10,false)],[(7,false)],[(11,false)],[(4,false),(5,true)],[(5,false),(6,true)],[(6,false),(4,true)],[(7,false),(7,true)]]
def FWCtx (i : Nat) : List (List Lit) := (FWLines.take i).reverse ++ FWBase
theorem FWStep0 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 0).map (clauseForm a)) (clauseForm a ([(3,false),(3,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 0) 0 (by decide))
theorem FWStep1 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 1).map (clauseForm a)) (clauseForm a ([(1,false)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 1) 2 (by decide))
theorem FWStep2 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 2).map (clauseForm a)) (clauseForm a ([(4,false),(3,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 2) 4 (by decide))
theorem FWStep3 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 3).map (clauseForm a)) (clauseForm a ([(3,false),(4,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 3) 6 (by decide))
theorem FWStep4 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 4).map (clauseForm a)) (clauseForm a ([(5,false),(3,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 4) 8 (by decide))
theorem FWStep5 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 5).map (clauseForm a)) (clauseForm a ([(3,false),(5,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 5) 10 (by decide))
theorem FWStep6 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 6).map (clauseForm a)) (clauseForm a ([(6,false),(3,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 6) 12 (by decide))
theorem FWStep7 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 7).map (clauseForm a)) (clauseForm a ([(3,false),(6,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 7) 14 (by decide))
theorem FWStep8 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 8).map (clauseForm a)) (clauseForm a ([(7,false),(1,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 8) 16 (by decide))
theorem FWStep9 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 9).map (clauseForm a)) (clauseForm a ([(1,false),(7,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 9) 18 (by decide))
theorem FWStep10 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 10).map (clauseForm a)) (clauseForm a ([(8,false),(4,false)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 10) 20 (by decide))
theorem FWStep11 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 11).map (clauseForm a)) (clauseForm a ([(4,true),(8,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 11) 22 (by decide))
theorem FWStep12 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 12).map (clauseForm a)) (clauseForm a ([(9,false),(5,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 12) 24 (by decide))
theorem FWStep13 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 13).map (clauseForm a)) (clauseForm a ([(9,false),(8,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 13) 26 (by decide))
theorem FWStep14 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 14).map (clauseForm a)) (clauseForm a ([(8,false),(5,false),(9,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 14) 28 (by decide))
theorem FWStep15 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 15).map (clauseForm a)) (clauseForm a ([(10,false),(6,false)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 15) 30 (by decide))
theorem FWStep16 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 16).map (clauseForm a)) (clauseForm a ([(10,false),(9,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 16) 32 (by decide))
theorem FWStep17 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 17).map (clauseForm a)) (clauseForm a ([(9,false),(6,true),(10,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 17) 34 (by decide))
theorem FWStep18 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 18).map (clauseForm a)) (clauseForm a ([(11,false),(7,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 18) 36 (by decide))
theorem FWStep19 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 19).map (clauseForm a)) (clauseForm a ([(7,false),(11,true)] : List Lit)) := by
  exact (clause_hyp a (FWCtx 19) 38 (by decide))
theorem FWStep20 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 20).map (clauseForm a)) (clauseForm a ([(3,false),(4,true)] : List Lit)) := by
  have h := resolution_object a [(3,false),(3,true)] [(3,false),(4,true)] 3 true (clause_hyp a (FWCtx 20) 19 (by decide)) (clause_hyp a (FWCtx 20) 16 (by decide))
  exact weakening_object a (resolved [(3,false),(3,true)] [(3,false),(4,true)] 3 true) [(3,false),(4,true)] (dec_sub _ _ (by decide)) h
theorem FWStep21 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 21).map (clauseForm a)) (clauseForm a ([(5,false),(4,true)] : List Lit)) := by
  have h := resolution_object a [(3,false),(4,true)] [(5,false),(3,true)] 3 false (clause_hyp a (FWCtx 21) 0 (by decide)) (clause_hyp a (FWCtx 21) 16 (by decide))
  exact weakening_object a (resolved [(3,false),(4,true)] [(5,false),(3,true)] 3 false) [(5,false),(4,true)] (dec_sub _ _ (by decide)) h
theorem FWStep22 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 22).map (clauseForm a)) (clauseForm a ([(5,false),(4,true),(6,true)] : List Lit)) := by
  exact weakening_object a [(5,false),(4,true)] [(5,false),(4,true),(6,true)] (dec_sub _ _ (by decide)) (clause_hyp a (FWCtx 22) 0 (by decide))
theorem FWStep23 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 23).map (clauseForm a)) (clauseForm a ([(9,false),(4,false)] : List Lit)) := by
  have h := resolution_object a [(9,false),(8,true)] [(8,false),(4,false)] 8 true (clause_hyp a (FWCtx 23) 9 (by decide)) (clause_hyp a (FWCtx 23) 12 (by decide))
  exact weakening_object a (resolved [(9,false),(8,true)] [(8,false),(4,false)] 8 true) [(9,false),(4,false)] (dec_sub _ _ (by decide)) h
theorem FWStep24 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 24).map (clauseForm a)) (clauseForm a ([(10,false),(4,false)] : List Lit)) := by
  have h := resolution_object a [(10,false),(9,true)] [(9,false),(4,false)] 9 true (clause_hyp a (FWCtx 24) 7 (by decide)) (clause_hyp a (FWCtx 24) 0 (by decide))
  exact weakening_object a (resolved [(10,false),(9,true)] [(9,false),(4,false)] 9 true) [(10,false),(4,false)] (dec_sub _ _ (by decide)) h
theorem FWStep25 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 25).map (clauseForm a)) (clauseForm a ([(10,false),(5,false),(6,true)] : List Lit)) := by
  have h := resolution_object a [(5,false),(4,true),(6,true)] [(10,false),(4,false)] 4 true (clause_hyp a (FWCtx 25) 2 (by decide)) (clause_hyp a (FWCtx 25) 0 (by decide))
  exact weakening_object a (resolved [(5,false),(4,true),(6,true)] [(10,false),(4,false)] 4 true) [(10,false),(5,false),(6,true)] (dec_sub _ _ (by decide)) h
theorem FWStep26 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 26).map (clauseForm a)) (clauseForm a ([(10,false),(5,true)] : List Lit)) := by
  have h := resolution_object a [(10,false),(9,true)] [(9,false),(5,true)] 9 true (clause_hyp a (FWCtx 26) 9 (by decide)) (clause_hyp a (FWCtx 26) 13 (by decide))
  exact weakening_object a (resolved [(10,false),(9,true)] [(9,false),(5,true)] 9 true) [(10,false),(5,true)] (dec_sub _ _ (by decide)) h
theorem FWStep27 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 27).map (clauseForm a)) (clauseForm a ([(10,false),(6,true)] : List Lit)) := by
  have h := resolution_object a [(10,false),(5,false),(6,true)] [(10,false),(5,true)] 5 false (clause_hyp a (FWCtx 27) 1 (by decide)) (clause_hyp a (FWCtx 27) 0 (by decide))
  exact weakening_object a (resolved [(10,false),(5,false),(6,true)] [(10,false),(5,true)] 5 false) [(10,false),(6,true)] (dec_sub _ _ (by decide)) h
theorem FWStep28 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 28).map (clauseForm a)) (clauseForm a ([(10,false)] : List Lit)) := by
  have h := resolution_object a [(10,false),(6,true)] [(10,false),(6,false)] 6 true (clause_hyp a (FWCtx 28) 0 (by decide)) (clause_hyp a (FWCtx 28) 12 (by decide))
  exact weakening_object a (resolved [(10,false),(6,true)] [(10,false),(6,false)] 6 true) [(10,false)] (dec_sub _ _ (by decide)) h
theorem FWStep29 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 29).map (clauseForm a)) (clauseForm a ([(7,false)] : List Lit)) := by
  have h := resolution_object a [(1,false)] [(7,false),(1,true)] 1 false (clause_hyp a (FWCtx 29) 27 (by decide)) (clause_hyp a (FWCtx 29) 20 (by decide))
  exact weakening_object a (resolved [(1,false)] [(7,false),(1,true)] 1 false) [(7,false)] (dec_sub _ _ (by decide)) h
theorem FWStep30 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 30).map (clauseForm a)) (clauseForm a ([(11,false)] : List Lit)) := by
  have h := resolution_object a [(7,false)] [(11,false),(7,true)] 7 false (clause_hyp a (FWCtx 30) 0 (by decide)) (clause_hyp a (FWCtx 30) 11 (by decide))
  exact weakening_object a (resolved [(7,false)] [(11,false),(7,true)] 7 false) [(11,false)] (dec_sub _ _ (by decide)) h
theorem FWStep31 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 31).map (clauseForm a)) (clauseForm a ([(4,false),(5,true)] : List Lit)) := by
  have h := resolution_object a [(4,false),(3,true)] [(3,false),(5,true)] 3 true (clause_hyp a (FWCtx 31) 28 (by decide)) (clause_hyp a (FWCtx 31) 25 (by decide))
  exact weakening_object a (resolved [(4,false),(3,true)] [(3,false),(5,true)] 3 true) [(4,false),(5,true)] (dec_sub _ _ (by decide)) h
theorem FWStep32 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 32).map (clauseForm a)) (clauseForm a ([(5,false),(6,true)] : List Lit)) := by
  have h := resolution_object a [(5,false),(3,true)] [(3,false),(6,true)] 3 true (clause_hyp a (FWCtx 32) 27 (by decide)) (clause_hyp a (FWCtx 32) 24 (by decide))
  exact weakening_object a (resolved [(5,false),(3,true)] [(3,false),(6,true)] 3 true) [(5,false),(6,true)] (dec_sub _ _ (by decide)) h
theorem FWStep33 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 33).map (clauseForm a)) (clauseForm a ([(6,false),(4,true)] : List Lit)) := by
  have h := resolution_object a [(6,false),(3,true)] [(3,false),(4,true)] 3 true (clause_hyp a (FWCtx 33) 26 (by decide)) (clause_hyp a (FWCtx 33) 29 (by decide))
  exact weakening_object a (resolved [(6,false),(3,true)] [(3,false),(4,true)] 3 true) [(6,false),(4,true)] (dec_sub _ _ (by decide)) h
theorem FWStep34 {n : Nat} (a : Nat→Form n) : Derives ((FWCtx 34).map (clauseForm a)) (clauseForm a ([(7,false),(7,true)] : List Lit)) := by
  have h := resolution_object a [(7,false),(1,true)] [(1,false),(7,true)] 1 true (clause_hyp a (FWCtx 34) 25 (by decide)) (clause_hyp a (FWCtx 34) 24 (by decide))
  exact weakening_object a (resolved [(7,false),(1,true)] [(1,false),(7,true)] 1 true) [(7,false),(7,true)] (dec_sub _ _ (by decide)) h
theorem FWChain {n : Nat} (a : Nat→Form n) : ProofChain (FWBase.map (clauseForm a)) (FWLines.map (clauseForm a)) := by
  exact .cons (FWStep0 a) (.cons (FWStep1 a) (.cons (FWStep2 a) (.cons (FWStep3 a) (.cons (FWStep4 a) (.cons (FWStep5 a) (.cons (FWStep6 a) (.cons (FWStep7 a) (.cons (FWStep8 a) (.cons (FWStep9 a) (.cons (FWStep10 a) (.cons (FWStep11 a) (.cons (FWStep12 a) (.cons (FWStep13 a) (.cons (FWStep14 a) (.cons (FWStep15 a) (.cons (FWStep16 a) (.cons (FWStep17 a) (.cons (FWStep18 a) (.cons (FWStep19 a) (.cons (FWStep20 a) (.cons (FWStep21 a) (.cons (FWStep22 a) (.cons (FWStep23 a) (.cons (FWStep24 a) (.cons (FWStep25 a) (.cons (FWStep26 a) (.cons (FWStep27 a) (.cons (FWStep28 a) (.cons (FWStep29 a) (.cons (FWStep30 a) (.cons (FWStep31 a) (.cons (FWStep32 a) (.cons (FWStep33 a) (.cons (FWStep34 a) (.nil)))))))))))))))))))))))))))))))))))
theorem FWGoal0 {n : Nat} (a : Nat→Form n) : Derives (FWBase.map (clauseForm a)) (clauseForm a [(4,true),(8,true)]) := by
  apply chain_discharge (FWChain a)
  exact clause_hyp a (FWCtx 35) 23 (by decide)
theorem FWGoal1 {n : Nat} (a : Nat→Form n) : Derives (FWBase.map (clauseForm a)) (clauseForm a [(8,false),(5,false),(9,true)]) := by
  apply chain_discharge (FWChain a)
  exact clause_hyp a (FWCtx 35) 20 (by decide)
theorem FWGoal2 {n : Nat} (a : Nat→Form n) : Derives (FWBase.map (clauseForm a)) (clauseForm a [(9,false),(6,true),(10,true)]) := by
  apply chain_discharge (FWChain a)
  exact clause_hyp a (FWCtx 35) 17 (by decide)
theorem FWGoal3 {n : Nat} (a : Nat→Form n) : Derives (FWBase.map (clauseForm a)) (clauseForm a [(10,false)]) := by
  apply chain_discharge (FWChain a)
  exact clause_hyp a (FWCtx 35) 6 (by decide)
theorem FWGoal4 {n : Nat} (a : Nat→Form n) : Derives (FWBase.map (clauseForm a)) (clauseForm a [(7,false),(11,true)]) := by
  apply chain_discharge (FWChain a)
  exact clause_hyp a (FWCtx 35) 15 (by decide)
theorem FWGoal5 {n : Nat} (a : Nat→Form n) : Derives (FWBase.map (clauseForm a)) (clauseForm a [(11,false)]) := by
  apply chain_discharge (FWChain a)
  exact clause_hyp a (FWCtx 35) 4 (by decide)
theorem FWGoal6 {n : Nat} (a : Nat→Form n) : Derives (FWBase.map (clauseForm a)) (clauseForm a [(4,false),(5,true)]) := by
  apply chain_discharge (FWChain a)
  exact clause_hyp a (FWCtx 35) 3 (by decide)
theorem FWGoal7 {n : Nat} (a : Nat→Form n) : Derives (FWBase.map (clauseForm a)) (clauseForm a [(5,false),(6,true)]) := by
  apply chain_discharge (FWChain a)
  exact clause_hyp a (FWCtx 35) 2 (by decide)
theorem FWGoal8 {n : Nat} (a : Nat→Form n) : Derives (FWBase.map (clauseForm a)) (clauseForm a [(6,false),(4,true)]) := by
  apply chain_discharge (FWChain a)
  exact clause_hyp a (FWCtx 35) 1 (by decide)
theorem FWGoal9 {n : Nat} (a : Nat→Form n) : Derives (FWBase.map (clauseForm a)) (clauseForm a [(7,false),(7,true)]) := by
  apply chain_discharge (FWChain a)
  exact clause_hyp a (FWCtx 35) 0 (by decide)
#print axioms FWStep0
#print axioms FWStep1
#print axioms FWStep2
#print axioms FWStep3
#print axioms FWStep4
#print axioms FWStep5
#print axioms FWStep6
#print axioms FWStep7
#print axioms FWStep8
#print axioms FWStep9
#print axioms FWStep10
#print axioms FWStep11
#print axioms FWStep12
#print axioms FWStep13
#print axioms FWStep14
#print axioms FWStep15
#print axioms FWStep16
#print axioms FWStep17
#print axioms FWStep18
#print axioms FWStep19
#print axioms FWStep20
#print axioms FWStep21
#print axioms FWStep22
#print axioms FWStep23
#print axioms FWStep24
#print axioms FWStep25
#print axioms FWStep26
#print axioms FWStep27
#print axioms FWStep28
#print axioms FWStep29
#print axioms FWStep30
#print axioms FWStep31
#print axioms FWStep32
#print axioms FWStep33
#print axioms FWStep34
#print axioms FWChain
#print axioms FWGoal0
#print axioms FWGoal1
#print axioms FWGoal2
#print axioms FWGoal3
#print axioms FWGoal4
#print axioms FWGoal5
#print axioms FWGoal6
#print axioms FWGoal7
#print axioms FWGoal8
#print axioms FWGoal9
def BWBase : List (List Lit) := [[(4,true),(8,true)],[(8,false),(5,false),(9,true)],[(9,false),(6,true),(10,true)],[(10,false)],[(7,false),(11,true)],[(11,false)],[(4,false),(5,true)],[(5,false),(6,true)],[(6,false),(4,true)],[(7,false),(7,true)],[(1,false),(7,true)],[(7,false),(1,true)],[(2,false)],[(3,false),(4,true)],[(4,false),(3,true)]]
def BWLines : List (List Lit) := [[(4,true),(8,true)],[(8,false),(5,false),(9,true)],[(9,false),(6,true),(10,true)],[(10,false)],[(7,false),(11,true)],[(11,false)],[(4,false),(5,true)],[(5,false),(6,true)],[(6,false),(4,true)],[(7,false),(7,true)],[(1,false),(7,true)],[(7,false),(1,true)],[(2,false)],[(3,false),(4,true)],[(4,false),(3,true)],[(5,false),(4,true)],[(5,false),(3,true)],[(3,false),(5,true)],[(6,false),(3,true)],[(4,false),(6,true)],[(3,false),(6,true)],[(5,false),(4,true),(9,true)],[(5,false),(4,true),(6,true),(10,true)],[(5,false),(4,true),(6,true)],[(5,false),(3,true),(6,true)],[(3,false),(3,true),(6,true)],[(3,false),(3,true)],[(7,false)],[(1,false)]]
def BWCtx (i : Nat) : List (List Lit) := (BWLines.take i).reverse ++ BWBase
theorem BWStep0 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 0).map (clauseForm a)) (clauseForm a ([(4,true),(8,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 0) 0 (by decide))
theorem BWStep1 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 1).map (clauseForm a)) (clauseForm a ([(8,false),(5,false),(9,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 1) 2 (by decide))
theorem BWStep2 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 2).map (clauseForm a)) (clauseForm a ([(9,false),(6,true),(10,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 2) 4 (by decide))
theorem BWStep3 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 3).map (clauseForm a)) (clauseForm a ([(10,false)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 3) 6 (by decide))
theorem BWStep4 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 4).map (clauseForm a)) (clauseForm a ([(7,false),(11,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 4) 8 (by decide))
theorem BWStep5 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 5).map (clauseForm a)) (clauseForm a ([(11,false)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 5) 10 (by decide))
theorem BWStep6 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 6).map (clauseForm a)) (clauseForm a ([(4,false),(5,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 6) 12 (by decide))
theorem BWStep7 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 7).map (clauseForm a)) (clauseForm a ([(5,false),(6,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 7) 14 (by decide))
theorem BWStep8 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 8).map (clauseForm a)) (clauseForm a ([(6,false),(4,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 8) 16 (by decide))
theorem BWStep9 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 9).map (clauseForm a)) (clauseForm a ([(7,false),(7,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 9) 18 (by decide))
theorem BWStep10 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 10).map (clauseForm a)) (clauseForm a ([(1,false),(7,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 10) 20 (by decide))
theorem BWStep11 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 11).map (clauseForm a)) (clauseForm a ([(7,false),(1,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 11) 22 (by decide))
theorem BWStep12 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 12).map (clauseForm a)) (clauseForm a ([(2,false)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 12) 24 (by decide))
theorem BWStep13 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 13).map (clauseForm a)) (clauseForm a ([(3,false),(4,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 13) 26 (by decide))
theorem BWStep14 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 14).map (clauseForm a)) (clauseForm a ([(4,false),(3,true)] : List Lit)) := by
  exact (clause_hyp a (BWCtx 14) 28 (by decide))
theorem BWStep15 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 15).map (clauseForm a)) (clauseForm a ([(5,false),(4,true)] : List Lit)) := by
  have h := resolution_object a [(5,false),(6,true)] [(6,false),(4,true)] 6 true (clause_hyp a (BWCtx 15) 7 (by decide)) (clause_hyp a (BWCtx 15) 6 (by decide))
  exact weakening_object a (resolved [(5,false),(6,true)] [(6,false),(4,true)] 6 true) [(5,false),(4,true)] (dec_sub _ _ (by decide)) h
theorem BWStep16 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 16).map (clauseForm a)) (clauseForm a ([(5,false),(3,true)] : List Lit)) := by
  have h := resolution_object a [(5,false),(4,true)] [(4,false),(3,true)] 4 true (clause_hyp a (BWCtx 16) 0 (by decide)) (clause_hyp a (BWCtx 16) 1 (by decide))
  exact weakening_object a (resolved [(5,false),(4,true)] [(4,false),(3,true)] 4 true) [(5,false),(3,true)] (dec_sub _ _ (by decide)) h
theorem BWStep17 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 17).map (clauseForm a)) (clauseForm a ([(3,false),(5,true)] : List Lit)) := by
  have h := resolution_object a [(3,false),(4,true)] [(4,false),(5,true)] 4 true (clause_hyp a (BWCtx 17) 3 (by decide)) (clause_hyp a (BWCtx 17) 10 (by decide))
  exact weakening_object a (resolved [(3,false),(4,true)] [(4,false),(5,true)] 4 true) [(3,false),(5,true)] (dec_sub _ _ (by decide)) h
theorem BWStep18 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 18).map (clauseForm a)) (clauseForm a ([(6,false),(3,true)] : List Lit)) := by
  have h := resolution_object a [(6,false),(4,true)] [(4,false),(3,true)] 4 true (clause_hyp a (BWCtx 18) 9 (by decide)) (clause_hyp a (BWCtx 18) 3 (by decide))
  exact weakening_object a (resolved [(6,false),(4,true)] [(4,false),(3,true)] 4 true) [(6,false),(3,true)] (dec_sub _ _ (by decide)) h
theorem BWStep19 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 19).map (clauseForm a)) (clauseForm a ([(4,false),(6,true)] : List Lit)) := by
  have h := resolution_object a [(4,false),(5,true)] [(5,false),(6,true)] 5 true (clause_hyp a (BWCtx 19) 12 (by decide)) (clause_hyp a (BWCtx 19) 11 (by decide))
  exact weakening_object a (resolved [(4,false),(5,true)] [(5,false),(6,true)] 5 true) [(4,false),(6,true)] (dec_sub _ _ (by decide)) h
theorem BWStep20 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 20).map (clauseForm a)) (clauseForm a ([(3,false),(6,true)] : List Lit)) := by
  have h := resolution_object a [(3,false),(4,true)] [(4,false),(6,true)] 4 true (clause_hyp a (BWCtx 20) 6 (by decide)) (clause_hyp a (BWCtx 20) 0 (by decide))
  exact weakening_object a (resolved [(3,false),(4,true)] [(4,false),(6,true)] 4 true) [(3,false),(6,true)] (dec_sub _ _ (by decide)) h
theorem BWStep21 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 21).map (clauseForm a)) (clauseForm a ([(5,false),(4,true),(9,true)] : List Lit)) := by
  have h := resolution_object a [(4,true),(8,true)] [(8,false),(5,false),(9,true)] 8 true (clause_hyp a (BWCtx 21) 20 (by decide)) (clause_hyp a (BWCtx 21) 19 (by decide))
  exact weakening_object a (resolved [(4,true),(8,true)] [(8,false),(5,false),(9,true)] 8 true) [(5,false),(4,true),(9,true)] (dec_sub _ _ (by decide)) h
theorem BWStep22 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 22).map (clauseForm a)) (clauseForm a ([(5,false),(4,true),(6,true),(10,true)] : List Lit)) := by
  have h := resolution_object a [(5,false),(4,true),(9,true)] [(9,false),(6,true),(10,true)] 9 true (clause_hyp a (BWCtx 22) 0 (by decide)) (clause_hyp a (BWCtx 22) 19 (by decide))
  exact weakening_object a (resolved [(5,false),(4,true),(9,true)] [(9,false),(6,true),(10,true)] 9 true) [(5,false),(4,true),(6,true),(10,true)] (dec_sub _ _ (by decide)) h
theorem BWStep23 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 23).map (clauseForm a)) (clauseForm a ([(5,false),(4,true),(6,true)] : List Lit)) := by
  have h := resolution_object a [(5,false),(4,true),(6,true),(10,true)] [(10,false)] 10 true (clause_hyp a (BWCtx 23) 0 (by decide)) (clause_hyp a (BWCtx 23) 19 (by decide))
  exact weakening_object a (resolved [(5,false),(4,true),(6,true),(10,true)] [(10,false)] 10 true) [(5,false),(4,true),(6,true)] (dec_sub _ _ (by decide)) h
theorem BWStep24 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 24).map (clauseForm a)) (clauseForm a ([(5,false),(3,true),(6,true)] : List Lit)) := by
  have h := resolution_object a [(5,false),(4,true),(6,true)] [(4,false),(3,true)] 4 true (clause_hyp a (BWCtx 24) 0 (by decide)) (clause_hyp a (BWCtx 24) 9 (by decide))
  exact weakening_object a (resolved [(5,false),(4,true),(6,true)] [(4,false),(3,true)] 4 true) [(5,false),(3,true),(6,true)] (dec_sub _ _ (by decide)) h
theorem BWStep25 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 25).map (clauseForm a)) (clauseForm a ([(3,false),(3,true),(6,true)] : List Lit)) := by
  have h := resolution_object a [(5,false),(3,true),(6,true)] [(3,false),(5,true)] 5 false (clause_hyp a (BWCtx 25) 0 (by decide)) (clause_hyp a (BWCtx 25) 7 (by decide))
  exact weakening_object a (resolved [(5,false),(3,true),(6,true)] [(3,false),(5,true)] 5 false) [(3,false),(3,true),(6,true)] (dec_sub _ _ (by decide)) h
theorem BWStep26 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 26).map (clauseForm a)) (clauseForm a ([(3,false),(3,true)] : List Lit)) := by
  have h := resolution_object a [(3,false),(3,true),(6,true)] [(6,false),(3,true)] 6 true (clause_hyp a (BWCtx 26) 0 (by decide)) (clause_hyp a (BWCtx 26) 7 (by decide))
  exact weakening_object a (resolved [(3,false),(3,true),(6,true)] [(6,false),(3,true)] 6 true) [(3,false),(3,true)] (dec_sub _ _ (by decide)) h
theorem BWStep27 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 27).map (clauseForm a)) (clauseForm a ([(7,false)] : List Lit)) := by
  have h := resolution_object a [(7,false),(11,true)] [(11,false)] 11 true (clause_hyp a (BWCtx 27) 22 (by decide)) (clause_hyp a (BWCtx 27) 21 (by decide))
  exact weakening_object a (resolved [(7,false),(11,true)] [(11,false)] 11 true) [(7,false)] (dec_sub _ _ (by decide)) h
theorem BWStep28 {n : Nat} (a : Nat→Form n) : Derives ((BWCtx 28).map (clauseForm a)) (clauseForm a ([(1,false)] : List Lit)) := by
  have h := resolution_object a [(7,false)] [(1,false),(7,true)] 7 false (clause_hyp a (BWCtx 28) 0 (by decide)) (clause_hyp a (BWCtx 28) 17 (by decide))
  exact weakening_object a (resolved [(7,false)] [(1,false),(7,true)] 7 false) [(1,false)] (dec_sub _ _ (by decide)) h
theorem BWChain {n : Nat} (a : Nat→Form n) : ProofChain (BWBase.map (clauseForm a)) (BWLines.map (clauseForm a)) := by
  exact .cons (BWStep0 a) (.cons (BWStep1 a) (.cons (BWStep2 a) (.cons (BWStep3 a) (.cons (BWStep4 a) (.cons (BWStep5 a) (.cons (BWStep6 a) (.cons (BWStep7 a) (.cons (BWStep8 a) (.cons (BWStep9 a) (.cons (BWStep10 a) (.cons (BWStep11 a) (.cons (BWStep12 a) (.cons (BWStep13 a) (.cons (BWStep14 a) (.cons (BWStep15 a) (.cons (BWStep16 a) (.cons (BWStep17 a) (.cons (BWStep18 a) (.cons (BWStep19 a) (.cons (BWStep20 a) (.cons (BWStep21 a) (.cons (BWStep22 a) (.cons (BWStep23 a) (.cons (BWStep24 a) (.cons (BWStep25 a) (.cons (BWStep26 a) (.cons (BWStep27 a) (.cons (BWStep28 a) (.nil)))))))))))))))))))))))))))))
theorem BWGoal0 {n : Nat} (a : Nat→Form n) : Derives (BWBase.map (clauseForm a)) (clauseForm a [(3,false),(3,true)]) := by
  apply chain_discharge (BWChain a)
  exact clause_hyp a (BWCtx 29) 2 (by decide)
theorem BWGoal1 {n : Nat} (a : Nat→Form n) : Derives (BWBase.map (clauseForm a)) (clauseForm a [(1,false)]) := by
  apply chain_discharge (BWChain a)
  exact clause_hyp a (BWCtx 29) 0 (by decide)
#print axioms BWStep0
#print axioms BWStep1
#print axioms BWStep2
#print axioms BWStep3
#print axioms BWStep4
#print axioms BWStep5
#print axioms BWStep6
#print axioms BWStep7
#print axioms BWStep8
#print axioms BWStep9
#print axioms BWStep10
#print axioms BWStep11
#print axioms BWStep12
#print axioms BWStep13
#print axioms BWStep14
#print axioms BWStep15
#print axioms BWStep16
#print axioms BWStep17
#print axioms BWStep18
#print axioms BWStep19
#print axioms BWStep20
#print axioms BWStep21
#print axioms BWStep22
#print axioms BWStep23
#print axioms BWStep24
#print axioms BWStep25
#print axioms BWStep26
#print axioms BWStep27
#print axioms BWStep28
#print axioms BWChain
#print axioms BWGoal0
#print axioms BWGoal1
end ATG.G2028
