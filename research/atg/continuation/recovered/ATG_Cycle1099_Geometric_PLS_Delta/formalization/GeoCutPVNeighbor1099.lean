import GeoCutPVMinBridge1099

/-! Actual intrinsic PV neighbor selector on sign assignments. An input
    clock supplies one pass per vertex, and the best candidate is retained.
    Local search minimizes the formed nonnegative uncut-weight objective. -/
namespace ATG.GeoCutPVNeighbor1099
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut
open ATG.GeoSISPVSums1097 ATG.GeoCutPVVerify1099 ATG.GeoCutPVCorr1099
open ATG.GeoCutPVCost1099 ATG.GeoCutPVMinBridge1099
noncomputable section
set_option maxHeartbeats 3000000

def score (q n a s:Nat):Nat:=evalCode costCode ![q,n,a,s]
def flip (a i s:Nat):Nat:=evalCode flipCode (push a ![i,s])

def candidateT : Term 6:=.app flipCode ![.var 4,.var 1,.var 5]
def bestScoreT : Term 6:=.app costCode ![.var 2,.var 3,.var 4,.var 0]
def flipScoreT : Term 6:=.app costCode ![.var 2,.var 3,.var 4,candidateT]
def bestStep : Code 6:=.compose (chooseT (leT (succ (.var 1)) (.var 3))
  (chooseT (leT flipScoreT bestScoreT) candidateT (.var 0)) (.var 0))

theorem candidate_eval (q n a s j b:Nat):evalTerm candidateT (stepArgs b j ![q,n,a,s])=flip a j s:=by
  unfold candidateT flip
  change evalCode flipCode (fun k=>evalTerm (![.var 4,.var 1,.var 5] k) (stepArgs b j ![q,n,a,s]))=_
  rw [eval_vec3]; rfl

theorem eval_vec4 {n:Nat}(x:Args n)(a b c d:Term n):
    (fun j=>evalTerm (![a,b,c,d] j) x)= ![evalTerm a x,evalTerm b x,evalTerm c x,evalTerm d x]:=by
  funext j; fin_cases j <;> rfl

theorem score_eval (q n a s j b:Nat):evalTerm bestScoreT (stepArgs b j ![q,n,a,s])=score q n a b:=by
  unfold bestScoreT score
  change evalCode costCode (fun k=>evalTerm (![.var 2,.var 3,.var 4,.var 0] k) (stepArgs b j ![q,n,a,s]))=_
  rw [eval_vec4]; rfl

theorem flipScore_eval (q n a s j b:Nat):evalTerm flipScoreT (stepArgs b j ![q,n,a,s])=score q n a (flip a j s):=by
  unfold flipScoreT score
  change evalCode costCode (fun k=>evalTerm (![.var 2,.var 3,.var 4,candidateT] k) (stepArgs b j ![q,n,a,s]))=_
  rw [eval_vec4,candidate_eval]; rfl

theorem bestStep_exact (q n a s j b:Nat):evalCode bestStep (stepArgs b j ![q,n,a,s])=
    if j<n ∧ score q n a (flip a j s)≤score q n a b then flip a j s else b:=by
  change evalTerm (chooseT (leT (succ (.var 1)) (.var 3))
    (chooseT (leT flipScoreT bestScoreT) candidateT (.var 0)) (.var 0)) _=_
  rw [chooseTerm_exact,chooseTerm_exact,leTerm_exact,leTerm_exact,flipScore_eval,score_eval,candidate_eval]
  change (if (if j+1≤n then 1 else 0)=0 then b else if (if score q n a (flip a j s)≤score q n a b then 1 else 0)=0 then b else flip a j s)=_
  by_cases hj:j<n <;> by_cases hs:score q n a (flip a j s)≤score q n a b <;> simp [show j+1≤n↔j<n by omega,hj,hs]

def bestStage (q n a s k:Nat):Nat:=stage (.compose (.var 3)) bestStep ![q,n,a,s] k

theorem flip_bound (a j s:Nat):flip a j s≤2^a.size:=by
  exact (Nat.size_le.mp (flipCode_size a j s)).le

theorem stage_bound (q n a s k:Nat):bestStage q n a s k≤max s (2^a.size):=by
  induction k with
  | zero=>exact Nat.le_max_left ..
  | succ k ih=>
    change evalCode bestStep (stepArgs (bestStage q n a s k) k ![q,n,a,s])≤_
    rw [bestStep_exact]; split
    · exact (flip_bound _ _ _).trans (Nat.le_max_right ..)
    · exact ih

theorem stage_optimal (q n a s k:Nat):score q n a (bestStage q n a s k)≤score q n a s ∧
    ∀ i,i<k→i<n→score q n a (bestStage q n a s k)≤score q n a (flip a i s):=by
  induction k with
  | zero=>exact ⟨Nat.le_refl _,fun i hi=>by omega⟩
  | succ k ih=>
    have he:bestStage q n a s (k+1)=if k<n ∧ score q n a (flip a k s)≤score q n a (bestStage q n a s k) then flip a k s else bestStage q n a s k:=bestStep_exact _ _ _ _ _ _
    rw [he]
    by_cases h:k<n ∧ score q n a (flip a k s)≤score q n a (bestStage q n a s k)
    · rw [if_pos h]
      refine ⟨h.2.trans ih.1,?_⟩
      intro i hi hn
      by_cases hk:i=k
      · subst i; exact Nat.le_refl _
      · exact h.2.trans (ih.2 i (by omega) hn)
    · rw [if_neg h]
      refine ⟨ih.1,?_⟩
      intro i hi hn
      by_cases hk:i=k
      · subst i; omega
      · exact ih.2 i (by omega) hn

def nextLoop : Code 5:=iterCode (.compose (.var 3)) bestStep (.compose (add (.var 4) (sh (.var 3) one)))
def nextCode : Code 4:=.compose (.app nextLoop ![.var 2,.var 0,.var 1,.var 2,.var 3])

theorem nextCode_exact (q n a s:Nat):evalCode nextCode ![q,n,a,s]=bestStage q n a s a.size:=by
  change evalCode nextLoop (fun j=>evalTerm (![.var 2,.var 0,.var 1,.var 2,.var 3] j) ![q,n,a,s])=_
  rw [eval_vec5]
  change evalCode nextLoop (push a ![q,n,a,s])=_
  unfold nextLoop
  rw [iter_eval (.compose (.var 3)) bestStep (.compose (add (.var 4) (sh (.var 3) one))) ![q,n,a,s] (fun c=>?_)]
  · rfl
  · change bestStage q n a s c.size≤s+2^(a.size*Nat.size 1)
    rw [Nat.size_one,Nat.mul_one]
    exact (stage_bound _ _ _ _ _).trans (max_le (Nat.le_add_right s (2^a.size)) (Nat.le_add_left (2^a.size) s))

theorem nextCode_bound (q n a s:Nat)(hs:s≤2^a.size):evalCode nextCode ![q,n,a,s]≤2^a.size:=by
  rw [nextCode_exact]; exact (stage_bound _ _ _ _ _).trans (max_le hs (Nat.le_refl _))

theorem nextCode_optimal (q n a s:Nat)(hn:n≤a.size):
    score q n a (evalCode nextCode ![q,n,a,s])≤score q n a s ∧
    ∀ i,i<n→score q n a (evalCode nextCode ![q,n,a,s])≤score q n a (flip a i s):=by
  rw [nextCode_exact]; exact ⟨(stage_optimal _ _ _ _ _).1,fun i hi=>(stage_optimal _ _ _ _ _).2 i (by omega) hi⟩

/-- Exact universal correctness law for the formed local-search neighbor.
    If even the best one-flip candidate cannot improve the current cost,
    the actual constructed untagged rank matrix passes its verifier. -/
theorem no_strict_improvement_accept (q n a s:Nat)(h:LegalCut q n a)
    (hmin:score q n a s≤score q n a (evalCode nextCode ![q,n,a,s])):
    evalCode cutVerifierCode ![q,n,a,evalCode corrCode ![n,a,s]]=1:=by
  apply formed_cost_min_accept _ _ _ _ h
  intro i hi; exact hmin.trans ((nextCode_optimal q n a s (legal_clock h)).2 i hi)

#print axioms nextCode_bound
#print axioms nextCode_optimal
#print axioms no_strict_improvement_accept
end
end ATG.GeoCutPVNeighbor1099
