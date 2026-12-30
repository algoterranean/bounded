import RowAgreement3149
import GrammarBits3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem readAgree3149(n T i j a U V:A.α)(hj:ltP A j (num M 5))
    (h:RowAgree3149 A P n T i U V):
    readI M q b n T i j a U↔readI M q b n T i j a V:=by
  unfold readI
  apply exists_congr;intro p
  constructor <;> rintro ⟨hp,hhead,ha⟩
  · exact ⟨hp,(headAgree3149 A P n T i U V j p h hj hp).mp hhead,(cellPairAgree3149 A P n T i U V j p a h hj hp).mp ha⟩
  · exact ⟨hp,(headAgree3149 A P n T i U V j p h hj hp).mpr hhead,(cellPairAgree3149 A P n T i U V j p a h hj hp).mpr ha⟩

include P in
theorem nextStateAgree3149(n T i r E U V:A.α)
    (hr:RankAgree3149 A P U V)(h:RowAgree3149 A P n T (sc M i) U V):
    nextStateI M q b n T i r E U↔nextStateI M q b n T i r E V:=by
  unfold nextStateI
  apply exists_congr;intro s
  constructor <;> rintro ⟨hs,hbit,hrank⟩
  · refine ⟨hs,(stateAgree3149 A P n T (sc M i) U V s h hs).mp hbit,?_⟩
    intro j hj hlt
    exact (hrank j hj hlt).trans (rankBitAgree3149 A P U V s j hr hs ((strictPA3085 A P _ _).mp hlt))
  · refine ⟨hs,(stateAgree3149 A P n T (sc M i) U V s h hs).mpr hbit,?_⟩
    intro j hj hlt
    exact (hrank j hj hlt).trans (rankBitAgree3149 A P U V s j hr hs ((strictPA3085 A P _ _).mp hlt)).symm

include P in
theorem nextInputAgree3149(n T i r old E U V:A.α)
    (h:RowAgree3149 A P n T (sc M i) U V):
    nextInputI M q b n T i r old E U↔nextInputI M q b n T i r old E V:=by
  unfold nextInputI
  apply exists_congr;intro a
  apply and_congr Iff.rfl;apply and_congr Iff.rfl
  apply exists_congr;intro p
  constructor <;> rintro ⟨hp,hbit,hm⟩
  · exact ⟨hp,(inputAgree3149 A P n T (sc M i) U V p h hp).mp hbit,hm⟩
  · exact ⟨hp,(inputAgree3149 A P n T (sc M i) U V p h hp).mpr hbit,hm⟩

include P in
theorem workUpdateAgree3149(n T i j old wr U V:A.α)(hj:ltP A j (num M 5))
    (h0:RowAgree3149 A P n T i U V)(h1:RowAgree3149 A P n T (sc M i) U V):
    workUpdateI M q b n T i j old wr U↔workUpdateI M q b n T i j old wr V:=by
  unfold workUpdateI
  apply forall_congr';intro x
  constructor <;> intro h hx
  · obtain ⟨hw,hother⟩:=h hx
    obtain ⟨h0a,h0b⟩:=cellAgree3149 A P n T i U V j x h0 hj hx
    obtain ⟨h1a,h1b⟩:=cellAgree3149 A P n T (sc M i) U V j x h1 hj hx
    refine ⟨fun he=>(cellPairAgree3149 A P n T (sc M i) U V j x wr h1 hj hx).mp (hw he),?_⟩
    intro he
    exact ⟨h0a.symm.trans ((hother he).1.trans h1a),h0b.symm.trans ((hother he).2.trans h1b)⟩
  · obtain ⟨hw,hother⟩:=h hx
    obtain ⟨h0a,h0b⟩:=cellAgree3149 A P n T i U V j x h0 hj hx
    obtain ⟨h1a,h1b⟩:=cellAgree3149 A P n T (sc M i) U V j x h1 hj hx
    refine ⟨fun he=>(cellPairAgree3149 A P n T (sc M i) U V j x wr h1 hj hx).mpr (hw he),?_⟩
    intro he
    exact ⟨h0a.trans ((hother he).1.trans h1a.symm),h0b.trans ((hother he).2.trans h1b.symm)⟩

include P in
theorem workAgree3149(n T i r E U V:A.α)
    (h0:RowAgree3149 A P n T i U V)(h1:RowAgree3149 A P n T (sc M i) U V):
    workI M q b n T i r E U↔workI M q b n T i r E V:=by
  unfold workI
  apply forall_congr';intro j
  apply imp_congr Iff.rfl
  constructor <;> intro h hj
  · obtain ⟨old,hold,hob,new,hnew,hnb,wr,hwr,hwrb,mv,hmv,hmvb,hm,hu⟩:=h hj
    have hj':ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj
    exact ⟨old,hold,(headAgree3149 A P n T i U V j old h0 hj' hold).mp hob,new,hnew,
      (headAgree3149 A P n T (sc M i) U V j new h1 hj' hnew).mp hnb,wr,hwr,hwrb,mv,hmv,hmvb,hm,
      (workUpdateAgree3149 A P n T i j old wr U V hj' h0 h1).mp hu⟩
  · obtain ⟨old,hold,hob,new,hnew,hnb,wr,hwr,hwrb,mv,hmv,hmvb,hm,hu⟩:=h hj
    have hj':ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj
    exact ⟨old,hold,(headAgree3149 A P n T i U V j old h0 hj' hold).mpr hob,new,hnew,
      (headAgree3149 A P n T (sc M i) U V j new h1 hj' hnew).mpr hnb,wr,hwr,hwrb,mv,hmv,hmvb,hm,
      (workUpdateAgree3149 A P n T i j old wr U V hj' h0 h1).mpr hu⟩

include P in
theorem liveAgree3149(n T i s E F U V:A.α)
    (hr:RankAgree3149 A P U V)(h0:RowAgree3149 A P n T i U V)(h1:RowAgree3149 A P n T (sc M i) U V):
    liveI M q b n T i s E U F↔liveI M q b n T i s E V F:=by
  unfold liveI
  apply exists_congr;intro p
  constructor <;> rintro ⟨hp,hb,a,ha,hinput,w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩
  · refine ⟨hp,(inputAgree3149 A P n T i U V p h0 hp).mp hb,a,ha,hinput,w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,?_,?_,?_,?_⟩
    · rcases hread with ⟨r0,r1,r2,r3,r4⟩
      exact ⟨(readAgree3149 A P _ _ _ _ _ _ _ (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 0 4 (by decide))) h0).mp r0,
        (readAgree3149 A P _ _ _ _ _ _ _ (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 1 4 (by decide))) h0).mp r1,
        (readAgree3149 A P _ _ _ _ _ _ _ (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 2 4 (by decide))) h0).mp r2,
        (readAgree3149 A P _ _ _ _ _ _ _ (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 3 4 (by decide))) h0).mp r3,
        (readAgree3149 A P _ _ _ _ _ _ _ (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 4 4 (by decide))) h0).mp r4⟩
    · exact (nextStateAgree3149 A P _ _ _ _ _ _ _ hr h1).mp hnext
    · exact (nextInputAgree3149 A P _ _ _ _ _ _ _ _ h1).mp hni
    · exact (workAgree3149 A P _ _ _ _ _ _ _ h0 h1).mp hwork
  · refine ⟨hp,(inputAgree3149 A P n T i U V p h0 hp).mpr hb,a,ha,hinput,w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,?_,?_,?_,?_⟩
    · rcases hread with ⟨r0,r1,r2,r3,r4⟩
      exact ⟨(readAgree3149 A P _ _ _ _ _ _ _ (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 0 4 (by decide))) h0).mpr r0,
        (readAgree3149 A P _ _ _ _ _ _ _ (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 1 4 (by decide))) h0).mpr r1,
        (readAgree3149 A P _ _ _ _ _ _ _ (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 2 4 (by decide))) h0).mpr r2,
        (readAgree3149 A P _ _ _ _ _ _ _ (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 3 4 (by decide))) h0).mpr r3,
        (readAgree3149 A P _ _ _ _ _ _ _ (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 4 4 (by decide))) h0).mpr r4⟩
    · exact (nextStateAgree3149 A P _ _ _ _ _ _ _ hr h1).mpr hnext
    · exact (nextInputAgree3149 A P _ _ _ _ _ _ _ _ h1).mpr hni
    · exact (workAgree3149 A P _ _ _ _ _ _ _ h0 h1).mpr hwork

include P in
theorem nativeStepAgree3149(n T i E F U V:A.α)
    (hr:RankAgree3149 A P U V)(h0:RowAgree3149 A P n T i U V)(h1:RowAgree3149 A P n T (sc M i) U V):
    Eval M (stepEnvI M q b n T i A.zero) (stringsI M E U F) (dynStep .decision (free 4) 0)↔
    Eval M (stepEnvI M q b n T i A.zero) (stringsI M E V F) (dynStep .decision (free 4) 0):=by
  change Eval M (stepEnvI M q b n T i (M).zero) (stringsI M E U F) (dynStep .decision (free 4) 0)↔Eval M (stepEnvI M q b n T i (M).zero) (stringsI M E V F) (dynStep .decision (free 4) 0)
  rw [dynStepExact M q b n T i E U F,dynStepExact M q b n T i E V F]
  unfold stepI
  apply exists_congr;intro s
  constructor <;> rintro ⟨hs,hbit,hlive,hfreeze⟩
  · refine ⟨hs,(stateAgree3149 A P n T i U V s h0 hs).mp hbit,fun h=>(liveAgree3149 A P n T i s E F U V hr h0 h1).mp (hlive h),?_⟩
    intro h j hj hlt
    have hj':ltP A j (width2965 A P q n T):=(strictPA3085 A P _ _).mp hlt
    exact (h0 j hj').symm.trans ((hfreeze h j hj hlt).trans (h1 j hj'))
  · refine ⟨hs,(stateAgree3149 A P n T i U V s h0 hs).mpr hbit,fun h=>(liveAgree3149 A P n T i s E F U V hr h0 h1).mpr (hlive h),?_⟩
    intro h j hj hlt
    have hj':ltP A j (width2965 A P q n T):=(strictPA3085 A P _ _).mp hlt
    exact (h0 j hj').trans ((hfreeze h j hj hlt).trans (h1 j hj').symm)

#print axioms readAgree3149
#print axioms nextStateAgree3149
#print axioms nextInputAgree3149
#print axioms workUpdateAgree3149
#print axioms workAgree3149
#print axioms liveAgree3149
#print axioms nativeStepAgree3149
end ATG.PAResearch.L2781
