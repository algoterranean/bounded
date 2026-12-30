import FullPAKernel2669
namespace ATG.PAResearch.L2677
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2669

-- Exact depth parameterization of the object's capture-avoiding substitution.
-- At each binder the map is transformed by the historical under operation.
def underN (s:TS):Nat→TS
  | 0=>s
  | d+1=>under (underN s d)
def liftN (t:PATerm):Nat→PATerm
  | 0=>t
  | d+1=>liftT (liftN t d)

theorem liftN_var (i d:Nat):liftN (.var i) d=.var (i+d):=by
  induction d with
  | zero=>rfl
  | succ d ih=>simp [liftN,ih,liftT,Nat.add_assoc]

theorem underN_below (s:TS) (d i:Nat) (h:i<d):underN s d i=.var i:=by
  induction d generalizing i with
  | zero=>omega
  | succ d ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      have hi:i<d:=by omega
      simp [underN,under,ih i hi,liftT]

theorem underN_at (s:TS) (d j:Nat):underN s d (d+j)=liftN (s j) d:=by
  induction d with
  | zero=>simp [underN,liftN]
  | succ d ih=>
    rw [show d+1+j=(d+j)+1 from by omega]
    simp only [underN,under,liftN,ih]

theorem instMap_depth (t:PATerm) (d i:Nat):
    underN (instMap t) d i =
      if i<d then .var i else if i=d then liftN t d else .var (i-1):=by
  by_cases h:i<d
  · simp [h,underN_below _ _ _ h]
  · have hi:d≤i:=by omega
    obtain ⟨j,hj⟩:∃j,i=d+j:=⟨i-d,by omega⟩
    rw [hj,underN_at]
    cases j with
    | zero=>simp [instMap]
    | succ j=>
      have hn:¬d+(j+1)<d:=by omega
      have he:¬d+(j+1)=d:=by omega
      simp [hn,he,instMap,liftN_var,Nat.add_comm]

theorem liftN_succ (t:PATerm) (d:Nat):liftN (.succ t) d=.succ (liftN t d):=by
  induction d with
  | zero=>rfl
  | succ d ih=>simp [liftN,ih,liftT]

theorem nextMap_depth (d i:Nat):
    underN nextMap d i =
      if i=d then .succ (.var d) else .var i:=by
  by_cases h:i<d
  · rw [underN_below _ _ _ h,if_neg (by omega)]
  · obtain ⟨j,hj⟩:∃j,i=d+j:=⟨i-d,by omega⟩
    rw [hj,underN_at]
    cases j with
    | zero=>
      simp [nextMap,liftN_succ,liftN_var]
    | succ j=>
      have he:¬d+(j+1)=d:=by omega
      simp [nextMap,he,liftN_var,Nat.add_comm]

theorem shiftMap_depth (d i:Nat):
    underN (fun j=>.var (j+1)) d i =
      if i<d then .var i else .var (i+1):=by
  by_cases h:i<d
  · simp [h,underN_below _ _ _ h]
  · obtain ⟨j,hj⟩:∃j,i=d+j:=⟨i-d,by omega⟩
    rw [hj,underN_at]
    rw [if_neg (by omega)]
    simp only [liftN_var]
    congr 1
    omega

#print axioms underN_below
#print axioms underN_at
#print axioms instMap_depth
#print axioms nextMap_depth
#print axioms shiftMap_depth
end ATG.PAResearch.L2677
