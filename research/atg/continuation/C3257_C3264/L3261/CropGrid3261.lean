import CropUnique3197
import StaticKeep3253
namespace ATG.PAResearch.L3261
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3245
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
structure CropAgreement3261(q b n T Z U V:A.α):Prop where
  rank : ∀a,ltP A a (rankSize2965 A P q b)→((M).bit a U↔(M).bit a V)
  state : ∀i s,leP A i Z→leP A s (sc M q)→
    ((M).bit (stateAtI M q b n T i s) U↔(M).bit (stateAtI M q b n Z i s) V)
  input : ∀i h,leP A i Z→leP A h (sc M n)→
    ((M).bit (inputAtI M q b n T i h) U↔(M).bit (inputAtI M q b n Z i h) V)
  head : ∀i j p,leP A i Z→ltP A j (num M 5)→leP A p Z→
    ((M).bit (headAtI M q b n T i j p) U↔(M).bit (headAtI M q b n Z i j p) V)
  cell : ∀i j p,leP A i Z→ltP A j (num M 5)→leP A p Z→
    (((M).bit (cellAtI M q b n T i j p) U↔(M).bit (cellAtI M q b n Z i j p) V)∧
    ((M).bit (sc M (cellAtI M q b n T i j p)) U↔(M).bit (sc M (cellAtI M q b n Z i j p)) V))

include P in
theorem cropGrid3261(q b n T Z e U:A.α)
    (hstatic:Static3229 A P q b e U):
    ∃V,(M).length V=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ Z) (width2965 A P q n Z)))∧
      Static3229 A P q b e V∧
      CropAgreement3261 A P q b n T Z U V:=by
  let R:=rankSize2965 A P q b
  let wz:=width2965 A P q n Z
  let wt:=width2965 A P q n T
  let HB:=headBase2973 A P q n
  let CBZ:=cellBase2965 A P q n Z
  let CBT:=cellBase2965 A P q n T
  let ZS:=A.succ Z
  let TS':=A.succ T
  let ρ:=cropParams3197 A U R wt HB CBZ CBT ZS TS'
  obtain ⟨V,hlen,hr,hrow⟩:=markedRowGrid2965 A P cropD3197 cropHeader3197 R ZS wz ρ
  have hrank:∀a,ltP A a R→((M).bit a U↔(M).bit a V):=by
    intro a ha
    have hh:=hr a ha
    unfold cropHeader3197 at hh
    rw [bitD_internal E H Q] at hh
    exact hh.symm
  have hlen':leP A R ((M).length V):=by
    rw [hlen]
    exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hCB:CBZ=A.add HB (A.mul (num M 5) ZS):=rfl
  have hWidth:wz=A.add CBZ (A.mul (num M 10) ZS):=widthExact2965 A P q n Z
  have hHBw:leP A HB wz:=le_trans A C _ _ _ (hCB.symm ▸ add_ge_left A _ _) (hWidth.symm ▸ add_ge_left A _ _)
  have raw(i off:A.α)(hi:leP A i Z)(ho:ltP A off wz):
      (M).bit (rowAddr2965 A R wz i off) V↔CropRel3197 A P off i U R wt HB CBZ CBT ZS TS':=by
    exact (hrow i off ((lt_succ_le A C _ _).mpr hi) ho).trans (cropExact3197 A P off i U R wt HB CBZ CBT ZS TS')
  have ctrl(i off:A.α)(hi:leP A i Z)(ho:ltP A off HB):
      (M).bit (rowAddr2965 A R wt i off) U↔(M).bit (rowAddr2965 A R wz i off) V:=
    ((raw i off hi (lt_le_trans A C _ _ _ ho hHBw)).trans (cropCtrl3197 A P off i U R wt HB CBZ CBT ZS TS' hCB ho)).symm
  have hstate(s:A.α)(hs:leP A s (sc M q)):ltP A s HB:=by
    rw [scEq3005 A P] at hs
    have hq:ltP A s (qSize2973 A P q):=by
      rw [qSize2973,show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
      exact (lt_succ_le A C _ _).mpr hs
    exact lt_le_trans A C _ _ _ hq (add_ge_left A _ _)
  have hin(h:A.α)(hh:leP A h (sc M n)):ltP A (A.add (qSize2973 A P q) h) HB:=by
    rw [scEq3005 A P] at hh
    have hlt:ltP A h (A.add n (num M 2)):=by
      rw [show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
      exact (lt_succ_le A C _ _).mpr hh
    exact add_lt_mono_left A C _ _ _ hlt
  have hc(i j p r:A.α)(hi:leP A i Z)(hj:ltP A j (num M 5))(hp:leP A p Z)(hr:r=A.zero∨r=oneA A):
      (M).bit (rowAddr2965 A R wt i (A.add CBT (prependBit A (cellIndex2973 A T j p) r))) U↔
      (M).bit (rowAddr2965 A R wz i (A.add CBZ (prependBit A (cellIndex2973 A Z j p) r))) V:=by
    have hidx:=cellIndexBound2973 A P Z j p hj hp
    have hoff:=cellOffsetBound2973 A P Z _ r hidx hr
    have hh:ltP A (A.add CBZ (prependBit A (cellIndex2973 A Z j p) r)) wz:=by
      rw [hWidth];exact add_lt_mono_left A C _ _ CBZ hoff
    have hr':ltP A r (num M 2):=by
      rw [numTwo2965 A P]
      rcases hr with rfl|rfl
      · exact succ_pos A C _
      · exact lt_self_succ A C _
    have he:=cropCell3197 A P i U R wt HB CBZ CBT ZS TS' j p r hCB hj ((lt_succ_le A C _ _).mpr hp) hr'
    unfold prependBit cellIndex2973
    rw [←numTwo2965 A P]
    exact ((raw i _ hi (by unfold prependBit cellIndex2973 at hh;rw [←numTwo2965 A P] at hh;exact hh)).trans he).symm
  refine ⟨V,hlen,staticKeep3253 A P q b e U V hstatic hlen' (fun a ha=>(hrank a ha).symm),hrank,?_,?_,?_,?_⟩
  · intro i s hi hs
    rw [stateAddr2973 A P,stateAddr2973 A P];exact ctrl i s hi (hstate s hs)
  · intro i h hi hh
    rw [inputAddr2973 A P,inputAddr2973 A P];exact ctrl i _ hi (hin h hh)
  · intro i j p hi hj hp
    rw [anyHeadAddr2989 A P,anyHeadAddr2989 A P]
    have hlt:=offsetHeadBound3197 A P HB ZS j p hj ((lt_succ_le A C _ _).mpr hp)
    rw [←hCB] at hlt
    simpa only [rowAddr2965,add_assoc A C] using ((raw i _ hi (lt_le_trans A C _ _ _ hlt (hWidth.symm ▸ add_ge_left A _ _))).trans
      (cropHead3197 A P i U R wt HB CBZ CBT ZS TS' j p hCB hj ((lt_succ_le A C _ _).mpr hp))).symm
  · intro i j p hi hj hp
    constructor
    · rw [allCellAddr2973 A P,allCellAddr2973 A P]
      exact hc i j p A.zero hi hj hp (Or.inl rfl)
    · rw [allCellAddrLow2973 A P,allCellAddrLow2973 A P]
      exact hc i j p (oneA A) hi hj hp (Or.inr rfl)
#print axioms cropGrid3261
end ATG.PAResearch.L3261
