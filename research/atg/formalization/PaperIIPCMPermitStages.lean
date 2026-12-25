import PaperIIPCMPermitEventAlgebra

/-! Compose the local fixed-r event gates with the single explicit
parameter-preserving table interface. The literal bounds are the
supplied unary stage and row numbers; there is no unbounded wait. -/
namespace ATG.PaperII.PCMPermitStages
open PaperI.Native PCMKernelClosure PCMRecordFields ConePack
open PCMClockIndexed PCMRecordLocal PCMRecordHeadStep PCMRecordLengthOrder
open PCMExecutable PCMPermitNormalForm PCMPermitTableAlgebra PCMPermitEventAlgebra
open PCMLogOnePrefix
set_option maxHeartbeats 1000000

def unaryLeft (w:Word):Word:=List.replicate (left w).length true
def unaryRight (w:Word):Word:=List.replicate (right w).length true
theorem unaryLeft_rep:WRep unaryLeft:=
  PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) left ProducerBasic.unary_rep PCMLeft.left_rep
theorem unaryRight_rep:WRep unaryRight:=
  PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) right ProducerBasic.unary_rep PCMRight.right_rep

def rowRepack (w:Word):Word:=fields [unaryLeft,unaryRight] w
theorem rowRepack_rep:WRep rowRepack:=by
  apply fields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact unaryLeft_rep
  · exact unaryRight_rep

theorem rowRepack_exact (j:Nat)(s:Word):
    rowRepack (pairRaw (List.replicate j true) s)=row j s.length :=by
  simp [rowRepack,PCMClockIndexed.fields,unaryLeft,unaryRight,row,left_pair,right_pair]

def invalidLocal (r:Nat) (w:Word):Bool:=invalidRow r (rowRepack w)
theorem invalidLocal_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (invalidLocal r) :=
  PCMBooleanComp.boolComp (invalidRow r) rowRepack (invalidRow_rep K r E) rowRepack_rep

def invalidAtW (r:Nat) :Word→Bool:=anyOf (invalidLocal r) id id
theorem invalidAtW_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (invalidAtW r):=
  anyOf_rep K _ _ _ (invalidLocal_rep K r E) PCMIdentity.identity_rep PCMIdentity.identity_rep

theorem invalidAtW_exact (r:Nat)(w:Word):
    invalidAtW r w=invalidAt r w.length :=by
  apply Bool.eq_iff_iff.mpr
  rw [invalidAtW,anyOf_exact,invalid_exact]
  simp only [id_eq,invalidLocal,rowRepack_exact,invalidRow_exact,answered_mem]

def flagLocal (r:Nat) (w:Word):Bool:=invalidAtW r (left w)
theorem flagLocal_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (flagLocal r):=
  PCMBooleanComp.boolComp (invalidAtW r) left (invalidAtW_rep K r E) PCMLeft.left_rep

def flagW (r:Nat) :Word→Bool:=anyOf (flagLocal r) id id
theorem flagW_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (flagW r):=
  anyOf_rep K _ _ _ (flagLocal_rep K r E) PCMIdentity.identity_rep PCMIdentity.identity_rep

theorem flagW_exact (r:Nat)(w:Word):flagW r w=flagged r w.length:=by
  apply Bool.eq_iff_iff.mpr
  rw [flagW,anyOf_exact,flagged_exact]
  simp [flagLocal,invalidAtW_exact,left_pair,invalid_exact]

/-- Inclusive index list has final true sentinel at j=s, so the first
true index is precisely the proof-level progress with cap s. -/
def unresolvedLocal (r:Nat) (w:Word):Bool:=
  lenLE right left w || unresolvedRow r (rowRepack w)
theorem unresolvedLocal_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (unresolvedLocal r):=
  PCMBooleanClosure.disjunction _ _
    (lenLE_rep right left PCMRight.right_rep PCMLeft.left_rep)
    (PCMBooleanComp.boolComp (unresolvedRow r) rowRepack (unresolvedRow_rep K r E) rowRepack_rep)

theorem unresolvedLocal_exact (r j:Nat)(s:Word):
    unresolvedLocal r (pairRaw (List.replicate j true) s)=
      (decide (s.length≤j) || unresolved r j s.length) :=by
  have h:lenLE right left (pairRaw (List.replicate j true) s)=decide (s.length≤j):=by
    apply Bool.eq_iff_iff.mpr
    simp [lenLE_exact,left_pair,right_pair]
  rw [unresolvedLocal,h,rowRepack_exact,unresolvedRow_exact]

def progressW (r:Nat) (w:Word):Word:=
  progressWord (maskOf (unresolvedLocal r) id id w)

theorem progressW_rep (K:PTable)(r:Nat)(E:EventSource r):WRep (progressW r):=
  PCMWordCompFull.wordComp progressWord (maskOf (unresolvedLocal r) id id) progressWord_rep
    (maskOf_rep K _ _ _ (unresolvedLocal_rep K r E) PCMIdentity.identity_rep PCMIdentity.identity_rep)

theorem progressSentinel (u:Nat→Bool)(s:Nat):
    progressFast (fun j=>decide (s≤j) || u j) (s+1)=progressFast u s :=by
  let v:=fun j=>decide (s≤j)||u j
  have hv:∀ j<s,v j=u j:=by intro j hj; simp [v,show ¬s≤j by omega]
  have hp:∀ n≤s,progressFast v n=progressFast u n:=by
    intro n hn
    induction n with
    | zero=>rfl
    | succ n ih=>
      have hprev:=ih (by omega)
      rw [progressFast,progressFast,hprev,hv n (by omega)]
  have hsame:=hp s (by omega)
  have hl:progressFast u s≤s:=by rw [progressFast_exact];exact PCMFinite.progress_le _ _
  rw [progressFast,hsame]
  simp only [Nat.le_refl,decide_true,Bool.true_or,if_true]
  split <;> omega

theorem progressW_exact (r:Nat)(w:Word):
    progressW r w=List.replicate (progress r w.length) true :=by
  rw [progressW,maskOf_exact]
  simp only [id_eq,unresolvedLocal_exact]
  change List.replicate ((mask (fun j=>decide (w.length≤j)||unresolved r j w.length)
      (w.length+1)).findIdx id) true=_
  rw [←progress_idx,progressSentinel]
  rfl

#print axioms rowRepack_rep
#print axioms rowRepack_exact
#print axioms invalidLocal_rep
#print axioms invalidAtW_rep
#print axioms invalidAtW_exact
#print axioms flagLocal_rep
#print axioms flagW_rep
#print axioms flagW_exact
#print axioms unresolvedLocal_rep
#print axioms unresolvedLocal_exact
#print axioms progressW_rep
#print axioms progressSentinel
#print axioms progressW_exact
end ATG.PaperII.PCMPermitStages
