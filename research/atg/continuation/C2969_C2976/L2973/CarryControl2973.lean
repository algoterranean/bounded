import PackedCarry2965
import DynamicStep2957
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

noncomputable def qSize2973(q:A.α):A.α:=A.add q (num M 2)
noncomputable def headBase2973(q n:A.α):A.α:=A.add (qSize2973 A P q) (A.add n (num M 2))

def controlsEnv2973(QB HB stride h s:A.α):A.Env:=
  Arithmetic.push QB (Arithmetic.push HB (Arithmetic.push stride (Arithmetic.push h (fun _=>s))))
-- fields [off,row,n,x,cellBase,q+2,headBase,T+1,h,s]
-- Genuine one-hot state/input/head offsets. Other 4 heads stay at 0.
def controlD2973:DFormula:=
  dand (dlt (.var 0) (.var 4))
    (dor (.eq (.var 0) (.var 9))
      (dor (.eq (.var 0) (.add (.var 5) (.var 8)))
        (dor (.eq (.var 0) (.add (.var 6) (.succ (.var 1))))
          (.ex (dand (dand (dlt .zero (.var 0)) (dlt (.var 0) (.succ (.succ (.succ (.succ (.succ .zero)))))))
            (.eq (.var 1) (.add (.var 7) (.mul (.var 0) (.var 8)))))))))

include P in
theorem controlExact2973(n x B QB HB stride h s i off:A.α):
    feval E (Arithmetic.push off (Arithmetic.push i (carryParams2965 A n x B
      (controlsEnv2973 A QB HB stride h s)))) controlD2973↔
    ltP A off B∧(off=s∨off=A.add QB h∨off=A.add HB (A.succ i)∨
      ∃j,ltP A A.zero j∧ltP A j (num M 5)∧off=A.add HB (A.mul j stride)):=by
  unfold controlD2973
  rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dor_eval,Arithmetic.dor_eval,
      Arithmetic.dor_eval]
  change (ltP A off B∧(off=s∨off=A.add QB h∨off=A.add HB (A.succ i)∨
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
theorem controlSupport2973(q n T h s x i off:A.α)
    (hf:feval E (Arithmetic.push off (Arithmetic.push i (carryParams2965 A n x
      (cellBase2965 A P q n T) (controlsEnv2973 A (qSize2973 A P q)
        (headBase2973 A P q n) (A.succ T) h s)))) controlD2973):
    ltP A off (cellBase2965 A P q n T):=
  ((controlExact2973 A P _ _ _ _ _ _ _ _ _ _).mp hf).1

include P in
theorem headBaseLe2973(q n T:A.α):
    leP A (headBase2973 A P q n) (cellBase2965 A P q n T):=add_ge_left A _ _

include P in
theorem stateBelow2973(q n T s:A.α)(hs:ltP A s (qSize2973 A P q)):
    ltP A s (cellBase2965 A P q n T):=
  lt_le_trans A C _ _ _ hs (le_trans A C _ _ _ (add_ge_left A _ _) (headBaseLe2973 A P q n T))

include P in
theorem inputBelow2973(q n T h:A.α)(hh:ltP A h (A.add n (num M 2))):
    ltP A (A.add (qSize2973 A P q) h) (cellBase2965 A P q n T):=
  lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hh) (headBaseLe2973 A P q n T)

include P in
theorem headZeroBelow2973(q n T i:A.α)(hi:ltP A i T):
    ltP A (A.add (headBase2973 A P q n) (A.succ i)) (cellBase2965 A P q n T):=by
  have hi':ltP A (A.succ i) (A.succ T):=by
    obtain ⟨d,hd⟩:=hi
    exact ⟨d,by rw [succ_add A C,hd]⟩
  have hm:leP A (A.succ T) (A.mul (num M 5) (A.succ T)):=by
    have hn:leP A (oneA A) (num M 5):=by
      have he:num M 1=oneA A:=zero_add A C _
      rw [←he];exact numMono2965 A P 1 5 (by decide)
    exact mulInflates2925 A P _ _ hn
  exact add_lt_mono_left A C _ _ _ (lt_le_trans A C _ _ _ hi' hm)

include P in
theorem headOtherBelow2973(q n T j:A.α)(hj:ltP A j (num M 5)):
    ltP A (A.add (headBase2973 A P q n) (A.mul j (A.succ T))) (cellBase2965 A P q n T):=by
  have hm:=mul_lt_mono_left A C _ _ (A.succ T) (succ_pos A C T) hj
  rw [mul_comm A C (A.succ T) j,mul_comm A C (A.succ T) (num M 5)] at hm
  exact add_lt_mono_left A C _ _ _ hm

-- Exact old dynamic address normalization from the packed grid.
include P in
theorem stateAddr2973(q b n T i s:A.α):
    stateAtI M q b n T i s=rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i s:=rfl
include P in
theorem inputAddr2973(q b n T i h:A.α):
    inputAtI M q b n T i h=rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (A.add (qSize2973 A P q) h):=rfl
include P in
theorem headZeroAddr2973(q b n T i:A.α):
    headAtI M q b n T i A.zero (A.succ i)=rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (A.add (headBase2973 A P q n) (A.succ i)):=by
  unfold headAtI rowBaseI rowAddr2965 rankSize2965 width2965 headBase2973 qSize2973 sc
  change A.add (A.add (A.mul (A.add q (num M 2)) b) (A.mul i (A.add (rowSizeI M q n T) A.zero)))
    (A.add (A.add (A.add q (num M 2)) (A.add n (num M 2)))
      (A.add (A.mul A.zero (A.add T (oneA A))) (A.succ i)))=_
  rw [zero_mul A C,zero_add A C]
include P in
theorem headOtherAddr2973(q b n T i j:A.α):
    headAtI M q b n T i j A.zero=rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (A.add (headBase2973 A P q n) (A.mul j (A.succ T))):=by
  unfold headAtI rowBaseI rowAddr2965 rankSize2965 width2965 headBase2973 qSize2973 sc
  change A.add (A.add (A.mul (A.add q (num M 2)) b) (A.mul i (A.add (rowSizeI M q n T) A.zero)))
    (A.add (A.add (A.add q (num M 2)) (A.add n (num M 2)))
      (A.add (A.mul j (A.add T (oneA A))) A.zero))=_
  rw [add_one A C]
  simp only [(C).add0]

-- Actual control bits in exactly the same marked W as all tape0 rows.
-- On rows i<T, state and input cursor fixed, tape0 cursor is i+1,
-- other four work heads zero. This is existence of true head/state slots
-- at actual addresses (full one-hot shape verification separate).
include P in
theorem packedControls2973(q b n T x h s:A.α)(hs:ltP A s (qSize2973 A P q))
    (hh:ltP A h (A.add n (num M 2)))(header:DFormula):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      (∀i,leP A i T→linkedTape2957 A P q b n T i x i W)∧
      ∀i,ltP A i T→
        (M).bit (stateAtI M q b n T i s) W∧
        (M).bit (inputAtI M q b n T i h) W∧
        (M).bit (headAtI M q b n T i A.zero (A.succ i)) W∧
        ∀j,ltP A A.zero j→ltP A j (num M 5)→(M).bit (headAtI M q b n T i j A.zero) W:=by
  let ρ:=controlsEnv2973 A (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s
  obtain ⟨W,hlen,_,hg,ht⟩:=linkedCarryGridFull2965 A P q b n T x controlD2973 header ρ
    (fun i off h=>controlSupport2973 A P _ _ _ _ _ _ _ _ h)
  refine ⟨W,hlen,ht,?_⟩
  intro i hi
  have hi':leP A i T:=lt_le A _ _ hi
  have hsB:=stateBelow2973 A P q n T s hs
  have hhB:=inputBelow2973 A P q n T h hh
  have h0B:=headZeroBelow2973 A P q n T i hi
  rw [stateAddr2973 A P,inputAddr2973 A P,headZeroAddr2973 A P]
  refine ⟨(hg i _ hi' hsB).mpr ?_,(hg i _ hi' hhB).mpr ?_,(hg i _ hi' h0B).mpr ?_,?_⟩
  · exact (controlExact2973 A P _ _ _ _ _ _ _ _ _ _).mpr ⟨hsB,Or.inl rfl⟩
  · exact (controlExact2973 A P _ _ _ _ _ _ _ _ _ _).mpr ⟨hhB,Or.inr (Or.inl rfl)⟩
  · exact (controlExact2973 A P _ _ _ _ _ _ _ _ _ _).mpr ⟨h0B,Or.inr (Or.inr (Or.inl rfl))⟩
  · intro j hj0 hj5
    have hjB:=headOtherBelow2973 A P q n T j hj5
    rw [headOtherAddr2973 A P]
    exact (hg i _ hi' hjB).mpr ((controlExact2973 A P _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hjB,Or.inr (Or.inr (Or.inr ⟨j,hj0,hj5,rfl⟩))⟩)

#print axioms controlExact2973
#print axioms headZeroBelow2973
#print axioms headOtherBelow2973
#print axioms headZeroAddr2973
#print axioms headOtherAddr2973
#print axioms packedControls2973
end ATG.PAResearch.L2781
