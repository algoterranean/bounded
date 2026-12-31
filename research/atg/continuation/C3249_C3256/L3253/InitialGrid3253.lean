import StaticKeep3253
namespace ATG.PAResearch.L3253
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
include P in
theorem initialGrid3253(q b n T e R F:A.α)(h:Static3229 A P q b e R):
    ∃V,(M).length V=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)))∧
    Static3229 A P q b e V∧shapeI2997 M q b n T A.zero V∧
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e V F) (dynInitial .decision 0):=by
  let B:=rankSize2965 A P q b
  let d:=width2965 A P q n T
  obtain ⟨W,hW,hRank,hRows⟩:=markedRowGrid2965 A P (.neg (.eq .zero .zero)) (bitD (.var 1) (.var 0)) B (A.succ T) d (fun _=>R)
  have hR:∀a,ltP A a B→((M).bit a W↔(M).bit a R):=by
    intro a ha;rw [hRank a ha,bitD_internal E H Q];rfl
  have hZero(off:A.α)(ho:ltP A off d):¬(M).bit (rowAddr2965 A B d A.zero off) W:=by
    intro hb
    exact ((hRows A.zero off (succ_pos A C _) ho).mp hb) rfl
  obtain ⟨a,b',hbeta⟩:=betaFive3245 A P (fun _=>A.zero)
  have hzT:leP A A.zero T:=zero_le A C _
  have hzq:leP A A.zero (sc M q):=zero_le A C _
  have hzn:leP A A.zero (sc M n):=zero_le A C _
  obtain ⟨V,Pv⟩:=packedFields3245 A P q b n T A.zero A.zero W A.zero A.zero a b' a b' a b' hzT hzq hzn
  have hStat:Static3229 A P q b e V:=staticKeep3253 A P q b e R V h
    (by rw [Pv.len];exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))
    (fun a ha=>(Pv.rank a ha).trans (hR a ha))
  have blank(j p:A.α)(hj:ltP A j (num M 5))(hp:leP A p T):pairAtI M V (cellAtI M q b n T A.zero j p) A.zero:=by
    classical
    by_cases he:p=A.zero
    · have hov:leP A (beta E a b' j) T:=by rw [hbeta j hj];exact hzT
      have hwv:leP A (beta E a b' j) (num M 2):=by rw [hbeta j hj];exact zero_le A C _
      have hp' := packedWrite3245 A P q b n T A.zero A.zero W V A.zero A.zero a b' a b' a b' j Pv hj hov hwv
      rw [hbeta j hj] at hp'
      simpa [he] using hp'
    · have hn:p≠beta E a b' j:=by rw [hbeta j hj];exact he
      obtain ⟨hb0,hb1⟩:=packedUnchanged3245 A P q b n T A.zero A.zero W V A.zero A.zero a b' a b' a b' j p Pv hj hp hn
      refine Or.inl ⟨rfl,fun hb=>?_,fun hb=>?_⟩
      · have ht:=(hb0.mp hb)
        rw [cellAddress3245 A P] at ht
        exact hZero _ (cellOffBound3245 A P q n T j p A.zero hj hp (Or.inl rfl)) ht
      · have ht:=(hb1.mp hb)
        rw [cellLowAddress3245 A P] at ht
        exact hZero _ (cellOffBound3245 A P q n T j p (oneA A) hj hp (Or.inr rfl)) ht
  refine ⟨V,Pv.len,hStat,?_,?_⟩
  · refine ⟨⟨A.zero,hzq,Pv.state⟩,⟨A.zero,hzn,Pv.input⟩,?_⟩
    intro j hj hj'
    have hJ:ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj'
    exact ⟨⟨A.zero,zero_le A C _,hzT,fun r hr=>by rw [Pv.head j r hJ hr,hbeta j hJ]⟩,
      fun p hp=>⟨A.zero,zero_le A C _,blank j p hJ hp⟩⟩
  · apply (initialExact3029 M q b n T e V F).mpr
    refine ⟨(Pv.state A.zero hzq).mpr rfl,(Pv.input A.zero hzn).mpr rfl,?_⟩
    intro j hj hj'
    have hJ:ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj'
    exact ⟨(Pv.head j A.zero hJ hzT).mpr (hbeta j hJ).symm,fun p hp=>blank j p hJ hp⟩
#print axioms initialGrid3253
end ATG.PAResearch.L3253
