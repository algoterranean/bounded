import CarryLocal3005
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Cleared prefix at first zero; the successor backing word agrees
-- away from the changed zero digit, in every PA model.
include P in
theorem falseFinishBit3013(x n k:A.α)(hk:ltP A k n)(hpre:lowerOnes2941 A P x k)
    (hz:¬(M).bit k x):
    (M).bit k (A.succ x)∧∀j,ltP A j n→j≠k→
      ((leP A k j∧(M).bit j x)↔(M).bit j (A.succ x)):=by
  obtain ⟨y,hy⟩:=clearedExists2949 A P x n k
  obtain ⟨_,hb,he⟩:=clearFalseFinish2949 A P x n k y hk hpre hz hy
  exact ⟨hb,fun j hj hne=>(hy.2 j hj).symm.trans (he j hj hne)⟩

include P in
theorem falseRead3013(q b n T x i k W:A.α)(hk:ltP A k n)(hp:leP A (A.succ k) T)
    (hz:¬(M).bit k x)(ht:linkedTape2957 A P q b n T i x k W):
    pairAtI M W (cellAtI M q b n T i A.zero (A.succ k)) (oneA A):=by
  obtain ⟨hlo,hhi⟩:=ht _ hp
  have hf:¬(leP A k k∧(M).bit k x):=fun h=>hz h.2
  exact Or.inr (Or.inl ⟨rfl,fun h=>hf ((tapeAtTrue2949 A P _ _ _ _ hk).mp (hlo.mp h)),
    hhi.mpr ((tapeAtFalse2949 A P _ _ _ _ hk).mpr hf)⟩)

include P in
theorem blankReadOverflow3013(q b n T x i W:A.α)(hp:leP A (A.succ n) T)
    (ht:linkedTape2957 A P q b n T i x n W):
    pairAtI M W (cellAtI M q b n T i A.zero (A.succ n)) A.zero:=by
  obtain ⟨hlo,hhi⟩:=ht _ hp
  exact Or.inl ⟨rfl,fun hb=>tapeAfterBlank2949 A P x n n n _ (le_refl A C _) (Or.inl rfl) (hlo.mp hb),
    fun hb=>tapeAfterBlank2949 A P x n n n _ (le_refl A C _) (Or.inr rfl) (hhi.mp hb)⟩

-- Exact unchanged physical pair bits outside first-zero cell, including
-- origin and all padding. New backing word = actual numerical successor.
include P in
theorem falseTritElse3013(x n k p r:A.α)(hk:ltP A k n)(hpre:lowerOnes2941 A P x k)
    (hz:¬(M).bit k x)(hp:p≠A.succ k)(hr:r=A.zero∨r=oneA A):
    tapeBitSpec2949 A P x n k (prependBit A p r)↔
      tapeBitSpec2949 A P (A.succ x) n A.zero (prependBit A p r):=by
  rcases zero_or_succ A C p with rfl|⟨j,rfl⟩
  · exact ⟨fun h=>False.elim (originBlank2957 A P x n k r hr h),
      fun h=>False.elim (originBlank2957 A P (A.succ x) n A.zero r hr h)⟩
  · by_cases hj:ltP A j n
    · have hne:j≠k:=fun he=>hp (congrArg A.succ he)
      have he: (leP A k j∧(M).bit j x)↔(leP A A.zero j∧(M).bit j (A.succ x)):=by
        rw [(falseFinishBit3013 A P x n k hk hpre hz).2 j hj hne]
        simp [zero_le A C j]
      rcases hr with rfl|rfl
      · change tapeBitSpec2949 A P x n k (tritAddr2949 A j A.zero)↔tapeBitSpec2949 A P (A.succ x) n A.zero (tritAddr2949 A j A.zero)
        rw [tapeAtTrue2949 A P _ _ _ _ hj,tapeAtTrue2949 A P _ _ _ _ hj,he]
      · change tapeBitSpec2949 A P x n k (tritAddr2949 A j (oneA A))↔tapeBitSpec2949 A P (A.succ x) n A.zero (tritAddr2949 A j (oneA A))
        rw [tapeAtFalse2949 A P _ _ _ _ hj,tapeAtFalse2949 A P _ _ _ _ hj,he]
    · have hn:=not_lt_le A C _ _ hj
      exact ⟨fun h=>False.elim (tapeAfterBlank2949 A P x n k j r hn hr h),
        fun h=>False.elim (tapeAfterBlank2949 A P (A.succ x) n A.zero j r hn hr h)⟩

-- Complete actual write of true at old false head, every other pair
-- unchanged, in the original native workUpdateI relation.
include P in
theorem falseWrite3013(q b n T x i k W:A.α)(hk:ltP A k n)(hpre:lowerOnes2941 A P x k)
    (hz:¬(M).bit k x)(h0:linkedTape2957 A P q b n T i x k W)
    (h1:linkedTape2957 A P q b n T (sc M i) (A.succ x) A.zero W):
    workUpdateI M q b n T i A.zero (A.succ k) (num M 2) W:=by
  intro p hp
  obtain ⟨hlo,hhi⟩:=h0 p hp
  obtain ⟨hlo',hhi'⟩:=h1 p hp
  constructor
  · intro he
    subst p
    have hb:leP A A.zero k∧(M).bit k (A.succ x):=
      ⟨zero_le A C _,(falseFinishBit3013 A P x n k hk hpre hz).1⟩
    exact Or.inr (Or.inr ⟨rfl,hlo'.mpr ((tapeAtTrue2949 A P _ _ _ _ hk).mpr hb),
      fun h=>((tapeAtFalse2949 A P _ _ _ _ hk).mp (hhi'.mp h)) hb⟩)
  · intro hne
    exact ⟨hlo.trans ((falseTritElse3013 A P x n k p A.zero hk hpre hz hne (Or.inl rfl)).trans hlo'.symm),
      hhi.trans ((falseTritElse3013 A P x n k p (oneA A) hk hpre hz hne (Or.inr rfl)).trans hhi'.symm)⟩

-- Overflow: blank one-past-end scanned cell stays blank, and all
-- other cells unchanged; no successor wrap-around arithmetic assumed.
include P in
theorem overflowWrite3013(q b n T x i W:A.α)
    (h0:linkedTape2957 A P q b n T i x n W)
    (h1:linkedTape2957 A P q b n T (sc M i) x n W):
    workUpdateI M q b n T i A.zero (A.succ n) A.zero W:=by
  intro p hp
  obtain ⟨hlo,hhi⟩:=h0 p hp
  obtain ⟨hlo',hhi'⟩:=h1 p hp
  constructor
  · intro he;subst p;exact blankReadOverflow3013 A P q b n T x (sc M i) W hp h1
  · intro _
    exact ⟨hlo.trans hlo'.symm,hhi.trans hhi'.symm⟩

#print axioms falseFinishBit3013
#print axioms falseRead3013
#print axioms blankReadOverflow3013
#print axioms falseTritElse3013
#print axioms falseWrite3013
#print axioms overflowWrite3013
end ATG.PAResearch.L2781
