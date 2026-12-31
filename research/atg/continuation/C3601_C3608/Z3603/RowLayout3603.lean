import OffsetAdvance3587
import SourceTag3595
namespace ATG.PAResearch.Z3603
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.Z3379 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def rowHead3603(k:A.α):A.α:=pairPos3587 A (num M 2) k
noncomputable def rowAct3603(d j:A.α):A.α:=A.add (A.succ (A.succ (rowHead3603 A P d))) j
include P in
theorem rowHeadMul3603(k:A.α):rowHead3603 A P k=A.add (num M 2) (A.mul (num M 2) k):=by
 have ht:num M 2=twoA A:=by
   change A.add (A.add A.zero (oneA A)) (oneA A)=twoA A
   rw [zero_add A C,add_one A C];rfl
 rw [rowHead3603,pairPos3587,ht,two_mul A C]
include P in
theorem rowLowMul3603(k:A.α):A.succ (rowHead3603 A P k)=A.add (num M 3) (A.mul (num M 2) k):=by
 rw [rowHeadMul3603 A P,numSucc2973 A P 2,succ_add A C]
include P in
theorem rowActMul3603(d j:A.α):
 rowAct3603 A P d j=A.add (A.add (num M 4) (A.mul (num M 2) d)) j:=by
 unfold rowAct3603
 rw [rowLowMul3603 A P,numSucc2973 A P 3]
 simp only [succ_add A C]
include P in
theorem rowHeadGe3603(k:A.α):leP A (num M 2) (rowHead3603 A P k):=by
 unfold rowHead3603 pairPos3587;exact add_ge_left A _ _
include P in
theorem rowHeadSucc3603(k:A.α):rowHead3603 A P (A.succ k)=A.succ (A.succ (rowHead3603 A P k)):=pairPosSucc3587 A P _ _
include P in
theorem rowLowLtHead3603(k d:A.α)(h:ltP A k d):ltP A (A.succ (rowHead3603 A P k)) (rowHead3603 A P d):=by
 have he:leP A (rowHead3603 A P (A.succ k)) (rowHead3603 A P d):=pairPosLe3587 A P _ _ _ ((succ_le_lt A C _ _).mpr h)
 rw [rowHeadSucc3603 A P] at he
 exact lt_le_trans A C _ _ _ (lt_self_succ A C _) he
include P in
theorem rowHeadVsLow3603(k i:A.α):rowHead3603 A P k≠A.succ (rowHead3603 A P i):=by
 intro he
 rcases trichotomy A C k i with h|h|h
 · have hlt:=rowLowLtHead3603 A P k i h
   have hh:ltP A (rowHead3603 A P k) (A.succ (rowHead3603 A P i)):=
     lt_trans A C _ _ _ (lt_self_succ A C _) (lt_trans A C _ _ _ hlt (lt_self_succ A C _))
   exact lt_irrefl A C _ (he ▸ hh)
 · subst i;exact lt_irrefl A C _ (he ▸ lt_self_succ A C _)
 · have hh:=rowLowLtHead3603 A P i k h
   exact lt_irrefl A C _ (he ▸ hh)
include P in
theorem rowActGtLow3603(d j:A.α):ltP A (A.succ (rowHead3603 A P d)) (rowAct3603 A P d j):=
 lt_le_trans A C _ _ _ (lt_self_succ A C _) (add_ge_left A _ _)
include P in
theorem rowHeadNotTag3603(k:A.α):
 rowHead3603 A P k≠A.zero∧rowHead3603 A P k≠num M 1:=by
 refine ⟨?_,?_⟩
 · intro he;have h:=rowHeadGe3603 A P k;rw [he] at h
   exact lt_not_le A C _ _ (numLt3362 A P 0 2 (by decide)) h
 · intro he;have h:=rowHeadGe3603 A P k;rw [he] at h
   exact lt_not_le A C _ _ (numLt3362 A P 1 2 (by decide)) h
include P in
theorem rowLowNotTag3603(k:A.α):
 A.succ (rowHead3603 A P k)≠A.zero∧A.succ (rowHead3603 A P k)≠num M 1:=by
 have h:leP A (num M 2) (A.succ (rowHead3603 A P k)):=
   le_trans A C _ _ _ (rowHeadGe3603 A P k) (lt_le A _ _ (lt_self_succ A C _))
 refine ⟨?_,?_⟩
 · intro he;rw [he] at h;exact lt_not_le A C _ _ (numLt3362 A P 0 2 (by decide)) h
 · intro he;rw [he] at h;exact lt_not_le A C _ _ (numLt3362 A P 1 2 (by decide)) h

include P in
theorem normalizedRowBit3603(j z q b e r d:A.α):
 RowBit3523 A P j z q b e r d↔
 (j=A.zero∧z=A.succ q)∨(j=num M 1∧z=q)∨
 (∃i,ltP A i d∧j=A.succ (rowHead3603 A P i))∨j=rowHead3603 A P d∨
 (∃k,ltP A k (num M 12)∧j=rowAct3603 A P d k∧
   (M).bit (A.add (A.add (sCodeRow M q b r) b) k) e):=by
 unfold RowBit3523
 simp only [rowActMul3603 A P]
 simp only [rowLowMul3603 A P]
 simp only [rowHeadMul3603 A P]

include P in
theorem rowStrokeHigh3603(z q b e r d k:A.α)(hk:ltP A k d):
 ¬RowBit3523 A P (rowHead3603 A P k) z q b e r d:=by
 rw [normalizedRowBit3603 A P]
 intro h;rcases h with h|h|h|h|h
 · exact (rowHeadNotTag3603 A P k).1 h.1
 · exact (rowHeadNotTag3603 A P k).2 h.1
 · obtain ⟨i,hi,he⟩:=h;exact rowHeadVsLow3603 A P k i he
 · have hl:=rowLowLtHead3603 A P k d hk
   exact lt_irrefl A C _ (lt_trans A C _ _ _ (lt_self_succ A C _) (h.symm ▸ hl))
 · obtain ⟨j,hj,he,_⟩:=h
   have hl:ltP A (rowHead3603 A P k) (rowAct3603 A P d j):=
    lt_trans A C _ _ _ (lt_self_succ A C _) (lt_trans A C _ _ _ (rowLowLtHead3603 A P k d hk)
       (lt_trans A C _ _ _ (lt_self_succ A C _) (rowActGtLow3603 A P d j)))
   exact lt_irrefl A C _ (he ▸ hl)
include P in
theorem rowStrokeLow3603(z q b e r d k:A.α)(hk:ltP A k d):
 RowBit3523 A P (A.succ (rowHead3603 A P k)) z q b e r d:=by
 rw [normalizedRowBit3603 A P];exact Or.inr (Or.inr (Or.inl ⟨k,hk,rfl⟩))
include P in
theorem rowTermHigh3603(z q b e r d:A.α):
 RowBit3523 A P (rowHead3603 A P d) z q b e r d:=by
 rw [normalizedRowBit3603 A P];exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
include P in
theorem rowTermLow3603(z q b e r d:A.α):
 ¬RowBit3523 A P (A.succ (rowHead3603 A P d)) z q b e r d:=by
 rw [normalizedRowBit3603 A P]
 intro h;rcases h with h|h|h|h|h
 · exact (rowLowNotTag3603 A P d).1 h.1
 · exact (rowLowNotTag3603 A P d).2 h.1
 · obtain ⟨i,hi,he⟩:=h
   have hl:=rowLowLtHead3603 A P i d hi
   have hl':ltP A (A.succ (rowHead3603 A P i)) (A.succ (rowHead3603 A P d)):=lt_trans A C _ _ _ hl (lt_self_succ A C _)
   exact lt_irrefl A C _ (he ▸ hl')
 · exact rowHeadVsLow3603 A P d d h.symm
 · obtain ⟨j,hj,he,_⟩:=h;exact lt_irrefl A C _ (he ▸ rowActGtLow3603 A P d j)
include P in
theorem rowActionBit3603(z q b e r d j:A.α)(hj:ltP A j (num M 12)):
 RowBit3523 A P (rowAct3603 A P d j) z q b e r d↔(M).bit (A.add (A.add (sCodeRow M q b r) b) j) e:=by
 rw [normalizedRowBit3603 A P]
 constructor
 · intro h
   have hl:=rowActGtLow3603 A P d j
   rcases h with h|h|h|h|h
   · have hh:leP A (num M 2) (rowAct3603 A P d j):=le_trans A C _ _ _ (rowHeadGe3603 A P d) (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) hl))
     rw [h.1] at hh;exact False.elim (lt_not_le A C _ _ (numLt3362 A P 0 2 (by decide)) hh)
   · have hh:leP A (num M 2) (rowAct3603 A P d j):=le_trans A C _ _ _ (rowHeadGe3603 A P d) (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) hl))
     rw [h.1] at hh;exact False.elim (lt_not_le A C _ _ (numLt3362 A P 1 2 (by decide)) hh)
   · obtain ⟨i,hi,he⟩:=h
     have hh:ltP A (A.succ (rowHead3603 A P i)) (rowAct3603 A P d j):=
       lt_trans A C _ _ _ (rowLowLtHead3603 A P i d hi) (lt_trans A C _ _ _ (lt_self_succ A C _) hl)
     exact False.elim (lt_irrefl A C _ (he ▸ hh))
   · have hh:ltP A (rowHead3603 A P d) (rowAct3603 A P d j):=lt_trans A C _ _ _ (lt_self_succ A C _) hl
     exact False.elim (lt_irrefl A C _ (h ▸ hh))
   · obtain ⟨k,hk,he,hbit⟩:=h
     have hEq:j=k:=add_cancel_left A C _ _ _ he
     subst k;exact hbit
 · intro h;exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,hj,rfl,h⟩)))
#print axioms rowHeadMul3603
#print axioms rowLowMul3603
#print axioms rowActMul3603
#print axioms rowHeadGe3603
#print axioms rowHeadSucc3603
#print axioms rowLowLtHead3603
#print axioms rowHeadVsLow3603
#print axioms rowActGtLow3603
#print axioms normalizedRowBit3603
#print axioms rowStrokeHigh3603
#print axioms rowStrokeLow3603
#print axioms rowTermHigh3603
#print axioms rowTermLow3603
#print axioms rowActionBit3603
end ATG.PAResearch.Z3603
