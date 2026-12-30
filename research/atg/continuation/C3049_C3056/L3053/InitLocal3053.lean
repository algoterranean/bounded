import InitScanGrid3053
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem initStableBlank3053(n T row j p W:A.α)(hne:¬(ltP A A.zero p∧leP A p j))
    (ht0:InitialTape3045 A P n T row j W)(ht1:InitialTape3045 A P n T (sc M row) j W):
    workUpdateI M q b n T row A.zero p A.zero W:=by
  intro z hz
  obtain ⟨hl,hh⟩:=ht0 z hz
  obtain ⟨hl',hh'⟩:=ht1 z hz
  constructor
  · intro he;subst z
    exact Or.inl ⟨rfl,hl',fun hb=>hne (hh'.mp hb)⟩
  · intro _
    exact ⟨⟨fun hb=>False.elim (hl hb),fun hb=>False.elim (hl' hb)⟩,hh.trans hh'.symm⟩

-- Generic actual liveStep with ScanFrame on both sides; the state1
-- allocation width remains separated from input extent. 
include P in
theorem scanFrameLive3053(n T row j jnext h hnext p pnext W F:A.α)(s a w:Nat)
    (hs:s<66)(ha:a<4)(hw:w<3)(hj:leP A j T)(hjn:leP A jnext T)
    (hh:leP A h (A.succ n))(hhn:leP A hnext (A.succ n))
    (haSym:inputSymbolI M n h (num M a) F)(hp:leP A p T)(hpn:leP A pnext T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))
    (f0:ScanFrame3053 A P n T row j h (num M s) p W)
    (f1:ScanFrame3053 A P n T (sc M row) jnext hnext (num M (liveDest3029 s a w)) pnext W)
    (hread:pairAtI M W (cellAtI M q b n T row A.zero p) (num M w))
    (hinput:inputMoveI M h hnext (num M ((liveActions3029 s a w).getD 5 0)) (sc M n))
    (hmove:moveI M p pnext (num M ((liveActions3029 s a w).getD 6 0)))
    (hwrite:workUpdateI M q b n T row A.zero p (num M ((liveActions3029 s a w).getD 0 0)) W):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  have hsize(s:Nat)(hs:s≤67):ltP A (num M s) (qSize2973 A P q):=by
    rw [qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ hs)
  have hin(z:A.α)(hz:leP A z (A.succ n)):ltP A z (A.add n (num M 2)):=by
    have hnum:num M 2=A.succ (A.succ A.zero):=by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl
    rw [hnum,(C).addS,(C).addS,(C).add0]
    exact (lt_succ_le A C _ _).mpr hz
  have hs1:liveDest3029 s a w≤67:=(spec.legal s a w hs ha hw).1
  have hz5:ltP A A.zero (num M 5):=by rw [numSucc2973 A P 4];exact succ_pos A C _
  obtain ⟨hs0,hi0,hh0⟩:=scanFrameOneHot3053 A P n T W h (num M s) row p j (hsize s (by omega)) (hin _ hh) hp f0
  obtain ⟨hst1,hi1,hh1⟩:=scanFrameOneHot3053 A P n T W hnext (num M (liveDest3029 s a w)) (sc M row) pnext jnext (hsize _ hs1) (hin _ hhn) hpn f1
  refine liveFullStep3029 A P n T h hnext row p pnext W F s a w hs ha hw hh hhn haSym hp hpn hrank
    ((hs0 _ (hsize s (by omega))).mpr rfl) ((hst1 _ (hsize _ hs1)).mpr rfl) ((hi0 _ (hin _ hh)).mpr rfl) ((hi1 _ (hin _ hhn)).mpr rfl)
    ((hh0 _ _ hz5 hp).mpr (Or.inl ⟨rfl,rfl⟩)) ((hh1 _ _ hz5 hpn).mpr (Or.inl ⟨rfl,rfl⟩))
    ?_ ?_ hread hinput hmove hwrite
  · intro l hl hl5
    exact ⟨(hh0 _ _ hl5 (zero_le A C _)).mpr (Or.inr ⟨hl,rfl⟩),
      (hh1 _ _ hl5 (zero_le A C _)).mpr (Or.inr ⟨hl,rfl⟩)⟩
  · exact fun l u hl hl5 hu=>⟨scanFrameBlank3053 A P n T row j h _ p W l u hj hl hl5 hu f0,
      scanFrameBlank3053 A P n T (sc M row) jnext hnext _ pnext W l u hjn hl hl5 hu f1⟩

-- Exact state0→1 initialization transition.
include P in
theorem initStart3053(n T W F:A.α)(hp:leP A (oneA A) T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))
    (f0:ScanFrame3053 A P n T A.zero A.zero A.zero A.zero A.zero W)
    (f1:ScanFrame3053 A P n T (sc M A.zero) A.zero (oneA A) (oneA A) (oneA A) W):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  have h1:num M 1=oneA A:=zero_add A C _
  have ht0:=scanFrameTape3053 A P n T A.zero A.zero A.zero A.zero A.zero W f0
  have ht1:=scanFrameTape3053 A P n T (sc M A.zero) A.zero (oneA A) (oneA A) (oneA A) W f1
  have hN:leP A (oneA A) (A.succ n):=(succ_le_lt A C _ _).mpr (succ_pos A C _)
  have hr:pairAtI M W (cellAtI M q b n T A.zero A.zero A.zero) A.zero:=by
    obtain ⟨hl,hh⟩:=ht0 A.zero (zero_le A C _)
    exact Or.inl ⟨rfl,hl,fun hb=>lt_irrefl A C _ (hh.mp hb).1⟩
  refine scanFrameLive3053 A P n T A.zero A.zero A.zero A.zero (oneA A) A.zero (oneA A) W F 0 0 0
    (by decide) (by decide) (by decide) (zero_le A C _) (zero_le A C _) (zero_le A C _) hN
    (Or.inl ⟨rfl,rfl⟩) (zero_le A C _) hp hrank f0 ?_ hr ?_ ?_ ?_
  · change ScanFrame3053 A P n T (sc M A.zero) A.zero (oneA A) (num M 1) (oneA A) W
    rw [h1];exact f1
  · change inputMoveI M A.zero (oneA A) (num M 2) (sc M n)
    exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨⟨zero_le A C _,fun he=>(C).noZero _ ((scEq3005 A P n).symm ▸ he.symm)⟩,
      (scEq3005 A P A.zero).symm⟩⟩)
  · exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P A.zero).symm⟩)
  · exact initStableBlank3053 A P n T A.zero A.zero A.zero W (fun he=>lt_irrefl A C _ he.1) ht0 ht1

#print axioms initStableBlank3053
#print axioms scanFrameLive3053
#print axioms initStart3053
end ATG.PAResearch.L2781
