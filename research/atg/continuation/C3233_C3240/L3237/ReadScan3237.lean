import DestDecode3229
import HeaderUnique3229
namespace ATG.PAResearch.L3237
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem inputSymbolTotal3237(n h F:A.α)(hh:leP A h (A.succ n)):
    ∃a,leP A a (num M 3)∧inputSymbolI M n h a F:=by
  classical
  by_cases hz:h=A.zero
  · exact ⟨A.zero,zero_le A C _,Or.inl ⟨hz,rfl⟩⟩
  by_cases he:h=A.succ n
  · exact ⟨num M 3,le_refl A C _,Or.inr (Or.inl ⟨he.trans (scEq3005 A P n).symm,rfl⟩)⟩
  obtain ⟨j,hj⟩:=(zero_or_succ A C h).resolve_left hz
  have hlt:ltP A h (A.succ n):=(strictPA3085 A P _ _).mp ⟨hh,he⟩
  rw [hj] at hlt
  have hjn:ltP A j n:=by
    have hj':leP A (A.succ j) n:=(lt_succ_le A C _ _).mp hlt
    exact (succ_le_lt A C _ _).mp hj'
  by_cases hb:(M).bit j F
  · exact ⟨num M 2,numMono2965 A P 2 3 (by decide),Or.inr (Or.inr ⟨j,lt_le A _ _ hjn,
      (strictPA3085 A P _ _).mpr hjn,hj.trans (scEq3005 A P j).symm,Or.inr ⟨hb,rfl⟩⟩)⟩
  · have hOne:num M 1=oneA A:=zero_add A C _
    exact ⟨oneA A,hOne ▸ numMono2965 A P 1 3 (by decide),Or.inr (Or.inr ⟨j,lt_le A _ _ hjn,
      (strictPA3085 A P _ _).mpr hjn,hj.trans (scEq3005 A P j).symm,Or.inl ⟨hb,rfl⟩⟩)⟩
include P in
theorem readWorkTotal3237(q b n T i W j:A.α)(h:shapeI2997 M q b n T i W)
    (hj:ltP A j (num M 5)):
    ∃a,leP A a (num M 2)∧readI M q b n T i j a W:=by
  obtain ⟨⟨p,_,hp,hhead⟩,hcell⟩:=h.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
  obtain ⟨v,hv,hpair⟩:=hcell p hp
  exact ⟨v,hv,p,hp,(hhead p hp).mpr rfl,hpair⟩
include P in
theorem scanDigitBound3237(x y:A.α)(k:Nat)(hx:leP A x (num M k))(hy:leP A y (num M 2)):
    leP A (A.add (A.mul (num M 3) x) y) (num M (3*k+2)):=by
  rw [numAdd2973 A P,numMul2981 A P]
  exact add_mono₂ A P _ _ _ _ (mul_mono₂ A P _ _ _ _ (le_refl A C _) hx) hy
include P in
theorem scanBound3237(s q a w0 w1 w2 w3 w4:A.α)(hs:ltP A s q)
    (ha:leP A a (num M 3))(h0:leP A w0 (num M 2))(h1:leP A w1 (num M 2))
    (h2:leP A w2 (num M 2))(h3:leP A w3 (num M 2))(h4:leP A w4 (num M 2)):
    ltP A (scanRowI M s a w0 w1 w2 w3 w4) (A.mul q (num M 972)):=by
  have hh:=scanDigitBound3237 A P _ _ 3 ha h0
  have hh:=scanDigitBound3237 A P _ _ 11 hh h1
  have hh:=scanDigitBound3237 A P _ _ 35 hh h2
  have hh:=scanDigitBound3237 A P _ _ 107 hh h3
  have hh:=scanDigitBound3237 A P _ _ 323 hh h4
  have hlast:ltP A (A.add (A.mul (num M 3)
      (A.add (A.mul (num M 3) (A.add (A.mul (num M 3)
        (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) a) w0)) w1)) w2)) w3)) w4) (num M 972):=by
    rw [numSucc2973 A P 971]
    exact (lt_succ_le A C _ _).mpr hh
  have hm:leP A (A.mul (A.succ s) (num M 972)) (A.mul q (num M 972)):=
    by
      rw [mul_comm A C (A.succ s),mul_comm A C q]
      exact mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hs)
  rw [succ_mul A C] at hm
  unfold scanRowI
  exact lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hlast) hm

-- Internal physical current row yields the actual selected table index.
include P in
theorem selectedScan3237(q b n T i W F s:A.α)
    (h:shapeI2997 M q b n T i W)(hs:ltP A s q):
    ∃hh a w0 w1 w2 w3 w4,
      leP A hh (sc M n)∧(M).bit (inputAtI M q b n T i hh) W∧
      leP A a (num M 3)∧inputSymbolI M n hh a F∧
      readI M q b n T i A.zero w0 W∧
      readI M q b n T i (num M 1) w1 W∧
      readI M q b n T i (num M 2) w2 W∧
      readI M q b n T i (num M 3) w3 W∧
      readI M q b n T i (num M 4) w4 W∧
      ltP A (scanRowI M s a w0 w1 w2 w3 w4) (A.mul q (num M 972)):=by
  obtain ⟨hh,hhb,hhead⟩:=h.2.1
  have hhb':leP A hh (A.succ n):=by rwa [←scEq3005 A P]
  obtain ⟨a,ha,his⟩:=inputSymbolTotal3237 A P n hh F hhb'
  have jb(k:Nat)(hk:k<5):ltP A (num M k) (num M 5):=by
    rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P k 4 (by omega))
  obtain ⟨w0,h0,hr0⟩:=readWorkTotal3237 A P q b n T i W _ h (jb 0 (by decide))
  obtain ⟨w1,h1,hr1⟩:=readWorkTotal3237 A P q b n T i W _ h (jb 1 (by decide))
  obtain ⟨w2,h2,hr2⟩:=readWorkTotal3237 A P q b n T i W _ h (jb 2 (by decide))
  obtain ⟨w3,h3,hr3⟩:=readWorkTotal3237 A P q b n T i W _ h (jb 3 (by decide))
  obtain ⟨w4,h4,hr4⟩:=readWorkTotal3237 A P q b n T i W _ h (jb 4 (by decide))
  exact ⟨hh,a,w0,w1,w2,w3,w4,hhb,(hhead hh hhb).mpr rfl,ha,his,hr0,hr1,hr2,hr3,hr4,
      scanBound3237 A P s q a w0 w1 w2 w3 w4 hs ha h0 h1 h2 h3 h4⟩
#print axioms inputSymbolTotal3237
#print axioms readWorkTotal3237
#print axioms scanDigitBound3237
#print axioms scanBound3237
#print axioms selectedScan3237
end ATG.PAResearch.L3237
