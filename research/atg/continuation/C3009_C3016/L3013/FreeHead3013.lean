import Shape2997
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

def freeCtlSpec3013(QB HB stride h s i off:A.α):Prop:=
  off=s∨off=A.add QB h∨off=A.add HB (i)∨
    ∃j,ltP A A.zero j∧ltP A j (num M 5)∧off=A.add HB (A.mul j stride)

include P in
theorem freeStateCtl3013(QB HB stride h s i off:A.α)(hbase:leP A QB HB)
    (hoff:ltP A off QB):
    freeCtlSpec3013 A P QB HB stride h s i off↔off=s:=by
  constructor
  · rintro (hs|hh|hh|⟨j,_,_,hh⟩)
    · exact hs
    · exact False.elim (lt_not_le A C _ _ hoff (hh.symm ▸ add_ge_left A _ _))
    · exact False.elim (lt_not_le A C _ _ hoff
        (hh.symm ▸ le_trans A C _ _ _ hbase (add_ge_left A _ _)))
    · exact False.elim (lt_not_le A C _ _ hoff
        (hh.symm ▸ le_trans A C _ _ _ hbase (add_ge_left A _ _)))
  · exact Or.inl

include P in
theorem freeInputCtl3013(QB HB stride h s i off:A.α)(hs:ltP A s QB)
    (hoff:leP A QB off)(hhi:ltP A off HB):
    freeCtlSpec3013 A P QB HB stride h s i off↔off=A.add QB h:=by
  constructor
  · rintro (he|he|he|⟨j,_,_,he⟩)
    · exact False.elim (lt_not_le A C _ _ hs (he ▸ hoff))
    · exact he
    · exact False.elim (lt_not_le A C _ _ hhi (he.symm ▸ add_ge_left A _ _))
    · exact False.elim (lt_not_le A C _ _ hhi (he.symm ▸ add_ge_left A _ _))
  · exact fun he=>Or.inr (Or.inl he)

-- Exact other-head slots cannot overlap: actual PA quotient/remainder
-- uniqueness for tape row positions j*stride+p, with p<stride.
include P in
theorem freeHeadCtl3013(QB HB stride h s i j p:A.α)
    (hbase:leP A QB HB)(hs:ltP A s QB)(hh:ltP A (A.add QB h) HB)
    (hi:ltP A (i) stride)(hp:ltP A p stride)(hj:ltP A j (num M 5))
    (hstride:ltP A A.zero stride):
    freeCtlSpec3013 A P QB HB stride h s i (rowAddr2965 A HB stride j p)↔
      (j=A.zero∧p=i)∨(ltP A A.zero j∧p=A.zero):=by
  have hge:leP A HB (rowAddr2965 A HB stride j p):=
    le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
  have hzero(k:A.α):rowAddr2965 A HB stride A.zero k=A.add HB k:=by
    unfold rowAddr2965;rw [zero_mul A C,(C).add0]
  have hone(k:A.α):rowAddr2965 A HB stride k A.zero=A.add HB (A.mul k stride):=by
    unfold rowAddr2965;rw [(C).add0]
  constructor
  · rintro (he|he|he|⟨k,hk,_,he⟩)
    · exact False.elim (lt_not_le A C _ _ hs (he ▸ le_trans A C _ _ _ hbase hge))
    · exact False.elim (lt_not_le A C _ _ hh (he ▸ hge))
    · rw [←hzero] at he
      exact Or.inl (rowAddrInject2965 A P _ _ _ _ _ _ hp hi he)
    · rw [←hone] at he
      obtain ⟨heq,hp0⟩:=rowAddrInject2965 A P _ _ _ _ _ _ hp hstride he
      exact Or.inr ⟨heq.symm ▸ hk,hp0⟩
  · rintro (⟨rfl,rfl⟩|⟨hj0,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl (hzero _)))
    · exact Or.inr (Or.inr (Or.inr ⟨j,hj0,hj,hone j⟩))

def freeControlD3013:DFormula:=
  dand (dlt (.var 0) (.var 4))
    (dor (.eq (.var 0) (.var 9))
      (dor (.eq (.var 0) (.add (.var 5) (.var 8)))
        (dor (.eq (.var 0) (.add (.var 6) (.var 1)))
          (.ex (dand (dand (dlt .zero (.var 0)) (dlt (.var 0) (.succ (.succ (.succ (.succ (.succ .zero)))))))
            (.eq (.var 1) (.add (.var 7) (.mul (.var 0) (.var 8)))))))))

include P in
theorem freeControlExact3013(n x B QB HB stride h s i off:A.α):
    feval E (Arithmetic.push off (Arithmetic.push i (carryParams2965 A n x B
      (controlsEnv2973 A QB HB stride h s)))) freeControlD3013↔
    ltP A off B∧(off=s∨off=A.add QB h∨off=A.add HB i∨
      ∃j,ltP A A.zero j∧ltP A j (num M 5)∧off=A.add HB (A.mul j stride)):=by
  unfold freeControlD3013
  rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dor_eval,Arithmetic.dor_eval,
      Arithmetic.dor_eval]
  change (ltP A off B∧(off=s∨off=A.add QB h∨off=A.add HB i∨
      ∃j,feval E _ (dand _ _)))↔_
  have h5:num M 5=A.succ (A.succ (A.succ (A.succ (A.succ A.zero)))):=by
    change A.add (A.add (A.add (A.add (A.add A.zero (oneA A)) (oneA A)) (oneA A)) (oneA A)) (oneA A)=_
    simp only [add_one A C]
  rw [h5]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply exists_congr
  intro j
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dlt_eval E H]
  change ((ltP A A.zero j∧ltP A j (A.succ (A.succ (A.succ (A.succ (A.succ A.zero))))))∧
    off=A.add HB (A.mul j stride))↔_
  simp only [and_assoc]

include P in
theorem freeControlSupport3013(q n T h s x i off:A.α)
    (hf:feval E (Arithmetic.push off (Arithmetic.push i (carryParams2965 A n x
      (cellBase2965 A P q n T) (controlsEnv2973 A (qSize2973 A P q)
        (headBase2973 A P q n) (A.succ T) h s)))) freeControlD3013):
    ltP A off (cellBase2965 A P q n T):=
  ((freeControlExact3013 A P _ _ _ _ _ _ _ _ _ _).mp hf).1

#print axioms freeControlExact3013
#print axioms freeControlSupport3013
#print axioms freeStateCtl3013
#print axioms freeInputCtl3013
#print axioms freeHeadCtl3013
end ATG.PAResearch.L2781
