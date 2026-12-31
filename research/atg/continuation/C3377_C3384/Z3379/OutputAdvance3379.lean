import OutputRead3379
import ActionDecode3229
namespace ATG.PAResearch.Z3379
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3339
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (feval teval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem outputLength_unique(q b n T row W l l':A.α)
    (hs:sOutputShape M q b n T row W)
    (hl:leP A l T)(hl':leP A l' T)
    (hb:(M).bit (sOutLen M q b n T row l) W)
    (hb':(M).bit (sOutLen M q b n T row l') W):
    l=l':=by
  obtain ⟨p,hpi,hp,hh,_⟩:=hs
  exact ((hh l hl).mp hb).trans ((hh l' hl').mp hb').symm

/- The next genuine search output lane is updated by the actual
   selected row's literal trit (0 silent, 1 emit false, 2 emit true).
   All earlier output bits are preserved; old length is unique. -/
include P in
theorem outputAction_advance(q b n T i r e W k act:A.α)
    (hs:sOutputShape M q b n T i W)
    (hn:sNextOut M q b n T i r e W)
    (hk:leP A k T)(hb:(M).bit (sOutLen M q b n T i k) W)
    (ha:pairAtI M e (sAction M q b r (num M 5)) act):
    ((act=A.zero∧(M).bit (sOutLen M q b n T (sc M i) k) W)∨
      (act≠A.zero∧leP A (sc M k) T∧
        (M).bit (sOutLen M q b n T (sc M i) (sc M k)) W∧
        ((M).bit (sOutBit M q b n T (sc M i) k) W↔act=num M 2)))∧
      ∀j,ltP A j k→
        ((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W):=by
  obtain ⟨old,ho,hob,new,hnb,hnbit,a,hab,hap,hmove,hprev⟩:=hn
  have he:old=k:=outputLength_unique A P q b n T i W old k hs ho hk hob hb
  subst old
  have hact:a=act:=pairUnique3229 A P e _ _ _ hap ha
  subst a
  refine ⟨?_,?_⟩
  · rcases hmove with ⟨hz,rfl⟩|⟨hh,rfl,hbit⟩
    · exact Or.inl ⟨hz,hnbit⟩
    · exact Or.inr ⟨hh,hnb,hnbit,hbit⟩
  · intro j hj
    exact hprev j (ATG.PAResearch.L2525.le_trans A C _ _ _ (lt_le A _ _ hj) hk) ((strictPA3085 A P _ _).mpr hj)

include P in
theorem emitZeroOne_exact(q b n T i r e W k:A.α)(v:Bool)
    (hs:sOutputShape M q b n T i W)
    (hn:sNextOut M q b n T i r e W)
    (hk:leP A k T)(hb:(M).bit (sOutLen M q b n T i k) W)
    (ha:pairAtI M e (sAction M q b r (num M 5)) (num M (if v then 2 else 1))):
    leP A (sc M k) T∧(M).bit (sOutLen M q b n T (sc M i) (sc M k)) W∧
      ((M).bit (sOutBit M q b n T (sc M i) k) W↔v=true)∧
      ∀j,ltP A j k→
        ((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W):=by
  obtain ⟨hmove,hprev⟩:=outputAction_advance A P q b n T i r e W k _ hs hn hk hb ha
  have hneq:num M (if v then 2 else 1)≠A.zero:=by
    intro hh
    have he: (if v then 2 else 1)=0:=numInj2981 A P hh
    cases v <;> simp at he
  rcases hmove with ⟨hz,_⟩|⟨_,hlen,hbit,hvalue⟩
  · exact False.elim (hneq hz)
  · refine ⟨hlen,hbit,hvalue.trans ?_,hprev⟩
    constructor
    · intro he
      have h: (if v then 2 else 1)=2:=numInj2981 A P he
      cases v <;> simp_all
    · intro hv;subst v;rfl

/- Literal output of the final actual search row (length lane equals
   full width). This is the same complete physical payload, not an
   arbitrary prefix of a longer output. -/
include P in
theorem finalCompletePayloadVal(F N cap p child q b n T row W:A.α)
    (hF:@RawHead3331 M F N)(hn:ltP A A.zero N)
    (hmax:MaxName3331 (GlobalRawCode M F N) cap)
    (hprefix:PrefixVal3339 A P child F p (A.succ cap))
    (hchild:NumericSat A P child)
    (hshape:sOutputShape M q b n T row W)
    (hLen:leP A (A.succ cap) T)(hhot:(M).bit (sOutLen M q b n T row (A.succ cap)) W)
    (hmatch:∀j,ltP A j (A.succ cap)→
      ((M).bit (sOutBit M q b n T row j) W↔(M).bit j p)):
    (∀j,leP A j T→((M).bit (sOutLen M q b n T row j) W↔j=A.succ cap))∧
      ∃v,(M).length v=A.succ (A.succ cap)∧(M).bit (A.succ cap) v∧
      (∀j,ltP A j (A.succ cap)→
        ((M).bit j v↔(M).bit (sOutBit M q b n T row j) W))∧
      Check A P rawCheckD (rawEnv A F v):=by
  obtain ⟨l,hli,hl,hh,htail⟩:=hshape
  have he:A.succ cap=l:=(hh _ hLen).mp hhot
  rw [←he] at hh
  exact ⟨hh,finalPayloadVal A P F N cap p child q b n T row W hF hn hmax hprefix hchild hmatch⟩

#print axioms outputLength_unique
#print axioms outputAction_advance
#print axioms emitZeroOne_exact
#print axioms finalCompletePayloadVal
end ATG.PAResearch.Z3379
