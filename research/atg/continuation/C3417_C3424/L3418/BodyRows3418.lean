import EmptyToken3410
namespace ATG.PAResearch.L3418
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3402 ATG.PAResearch.L3410
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def rowPlus3418 (start:A.α)(k:Nat):A.α:=A.add start (num M k)

theorem rowZero3418(start:A.α):rowPlus3418 A P start 0=start:=(C).add0 _
theorem rowSucc3418(start:A.α)(k:Nat):sc M (rowPlus3418 A P start k)=rowPlus3418 A P start (k+1):=by
  unfold rowPlus3418
  rw [scEq3005 A P,numSucc2973 A P,(C).addS]
include P in
theorem rowLt3418(start T:A.α)(k d:Nat)(hk:k<d)(h:leP A (rowPlus3418 A P start d) T):
    ltP A (rowPlus3418 A P start k) T:=
  lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start (numLt3362 A P k d hk)) h

include P in
theorem bodyBit3418(n F:A.α)(k:Nat)(v:Bool)(hk:ltP A (num M k) n)
    (hv:(M).bit (num M k) F ↔ v=true):
    inputSymbolI M n (num M (k+1)) (num M (if v then 2 else 1)) F:=by
  have he: num M (k+1)=sc M (num M k):=(scNum3370 A P k).symm
  refine Or.inr (Or.inr ⟨num M k,lt_le A _ _ hk,(strictPA3085 A P _ _).mpr hk,he,?_⟩)
  cases v
  · exact Or.inl ⟨fun h=>Bool.noConfusion (hv.mp h),(oneNum3370 A P).symm⟩
  · exact Or.inr ⟨hv.mpr rfl,rfl⟩

include P in
theorem bodyStep3418(raw:List Bool)(q b s dst mv im h h':Nat)(v:Bool)
    (hs:s<q)(hd:dst≤q+1)(hh:h≤1)(hh':h'≤1)
    (hm:mv≤2)(hm':h'=if mv=0 then h-1 else if mv=1 then h else h+1)
    (him:im=1∨im=2)
    (n T i W F:A.α)(k:Nat)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A (num M 1) T)
    (hk:ltP A (num M k) n)(hv:(M).bit (num M k) F ↔ v=true)
    (hFrame:VerifierFrame3410 A P (num M q) (num M b) n T i W (num M s) (num M (k+1)) (num M h))
    (hTable:StdVerifyRow3410 raw q b s (if v then 2 else 1) 2 dst 2 mv im):
    VerifierFrame3410 A P (num M q) (num M b) n T (sc M i) W (num M dst)
      (num M (k+1+if im=2 then 1 else 0)) (num M h'):=by
  have hIP:ltP A (num M (k+1)) (sc M n):=by
    rw [←scNum3370 A P,scEq3005 A P,scEq3005 A P]
    exact (lt_succ_le A C _ _).mpr ((succ_le_lt A C _ _).mpr hk)
  have hMarker:num M h=A.zero∨num M h=(M).one:=by
    interval_cases h
    · exact Or.inl rfl
    · exact Or.inr (oneNum3370 A P).symm
  have hMove:moveI M (num M h) (num M h') (num M mv):=by
    rw [hm']
    interval_cases mv
    · interval_cases h
      · exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
      · exact Or.inl ⟨rfl,Or.inr (scNum3370 A P 0).symm⟩
    · exact Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,(scNum3370 A P h).symm⟩)
  have hIM:inputMoveI M (num M (k+1)) (num M (k+1+if im=2 then 1 else 0)) (num M im) (sc M n):=by
    rcases him with rfl|rfl
    · exact Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr hIP,(scNum3370 A P (k+1)).symm⟩⟩)
  exact verifyMarkerStep3410 A P raw q b s _ dst mv im hs hd n T i _ _ _ _ W F hTrace hi
    (le_trans A C _ _ _ (numMono2965 A P h 1 hh) ho) (lt_le A _ _ hIP) (bodyBit3418 A P n F k v hk hv)
    hMarker hFrame hTable hMove hIM

#print axioms rowZero3418
#print axioms rowSucc3418
#print axioms rowLt3418
#print axioms bodyBit3418
#print axioms bodyStep3418
end ATG.PAResearch.L3418
