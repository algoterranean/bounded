import AppendRead3451
import Emitter3331
namespace ATG.PAResearch.Z3451
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "HV" => literalPAV03205 A P
local notation "BF" => basic_facts M HV (fun _=>A.zero)

-- A physical token occupies exactly three bits, including its last
-- offset, in an arbitrary (possibly nonstandard) PA model.
include P in
theorem tokenInside3451(j N off:A.α)(hj:strict M j N)(ho:(M).le off (nv M 2)):
    ltP A (A.add (A.mul (nv M 3) j) off) (A.mul (nv M 3) N):=by
  have hoff3:strict M off (nv M 3):=by
    have he:(nv M 3)=suc M (nv M 2):=by rw [suc,←nv_one BF HV (fun _=>A.zero),nv_add BF]
    rw [he];exact ((BF).B11 _ _).mp ho
  apply (strictPA3085 A P _ _).mp
  change strict M ((M).add ((M).mul (nv M 3) j) off) ((M).mul (nv M 3) N)
  rw [ATGPaperIIIV0MoreArith.mul_comm BF HV (fun _=>A.zero) (nv M 3) j,
      ATGPaperIIIV0MoreArith.mul_comm BF HV (fun _=>A.zero) (nv M 3) N]
  exact strict_le_trans BF HV (fun _=>A.zero) _ _ _
      (rect_inside_general BF HV (fun _=>A.zero) j j off (nv M 3) (ATGPaperIIIV0Arith.le_refl BF _) hoff3)
      (mul_mono BF HV (fun _=>A.zero) _ _ _ (suc_le_of_strict BF _ _ hj))

-- Exact raw token stream of the numeric concatenation. No further
-- emitter, word-equivalence oracle, or external standard-length argument.
include P in
theorem concatenatedCodes3451(F B V N L:A.α)(U:A.α→A.α→Prop)
    (hOld:BlockOK M A.zero N (GlobalRawCode M F N))
    (hNew:BlockOK M A.zero L U)
    (hCode:∀j c,U j c→(M).le c (nv M 5)∧RawCodeI M B j c)
    (hcat:MarkedConcat3443 A P (A.mul (nv M 3) N) (A.mul (nv M 3) L) F B V):
    ∀j c,GlobalRawCode M V (A.add N L) j c↔
      appendStream3331 (GlobalRawCode M F N) U N j c:=by
  let S:=appendStream3331 (GlobalRawCode M F N) U N
  have hblock:=append_block3331 BF HV (fun _=>A.zero) _ _ _ _ hOld hNew
  have hb(j c:A.α)(h:S j c):(M).le c (nv M 5)∧RawCodeI M V j c:=by
    rcases h with h|⟨t,rfl,ht⟩
    · refine ⟨h.2.1,?_⟩
      intro off ho
      exact (hcat.2.2.1 _ (tokenInside3451 A P j N off h.1 ho)).trans (h.2.2 off ho)
    · obtain ⟨hc,hr⟩:=hCode t c ht
      have hlt:strict M t L:=by
        simpa [show (M).add A.zero L=L from ATG.PAResearch.L2525.zero_add A C L] using (hNew.1 t c ht).2
      refine ⟨hc,?_⟩
      intro off ho
      change ((M).bit (A.add (A.mul (nv M 3) (A.add N t)) off) V↔MCodeBit M c off)
      rw [ATG.PAResearch.L2525.mul_add A C,ATG.PAResearch.L2525.add_assoc A C]
      exact (hcat.2.2.2 _ (tokenInside3451 A P t L off hlt ho)).trans (hr off ho)
  intro j c
  constructor
  · rintro ⟨hj,hc,hr⟩
    obtain ⟨t,ht⟩:=hblock.2.1 j ((BF).B9 _) (by simpa [ATGPaperIIIV0Arith.zero_add BF HV (fun _=>A.zero)] using hj)
    have hh:=hb j t ht
    have he:=rawCode_uniqueI BF HV (fun _=>A.zero) V j c t hc hh.1 hr hh.2
    rwa [he]
  · intro h
    exact ⟨by simpa [ATGPaperIIIV0Arith.zero_add BF HV (fun _=>A.zero)] using (hblock.1 j c h).2,(hb j c h).1,(hb j c h).2⟩

include P in
theorem concatenatedHead3451(F B V N L:A.α)
    (hcat:MarkedConcat3443 A P (A.mul (nv M 3) N) (A.mul (nv M 3) L) F B V):
    @RawHead3331 M V (A.add N L):=by
  unfold RawHead3331
  change (M).length V=sc M (A.mul (nv M 3) (A.add N L))∧(M).bit (A.mul (nv M 3) (A.add N L)) V
  rw [ATG.PAResearch.L2525.mul_add A C,scEq3005 A P]
  exact ⟨hcat.1,hcat.2.1⟩

-- Exact original raw Val on the actually read appended word.
include P in
theorem concatenatedUnitVal3451(F B V a N variableIndex pol cap:A.α)
    (hHead:@RawHead3331 M F N)(hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hp:pol=A.zero∨pol=oneA A)(hi:leP A variableIndex cap)
    (hCode:∀j c,SignedUnit3331 M variableIndex pol j c→RawCodeI M B j c)
    (hcat:MarkedConcat3443 A P (A.mul (nv M 3) N)
      (A.mul (nv M 3) (A.add variableIndex (nv M 5))) F B V):
    GlobalRawVerifier M V a (A.add N (A.add variableIndex (nv M 5)))↔
      GlobalRawVerifier M F a N∧((M).bit variableIndex a↔pol=oneA A):=by
  apply raw_append_val3331 BF HV (fun _=>A.zero) F V a N variableIndex pol cap hHead hg hcap hp hi
    (concatenatedHead3451 A P _ _ _ _ _ hcat)
  exact concatenatedCodes3451 A P _ _ _ _ _ _ hg.1
    (signedUnitGrammar3331 BF HV (fun _=>A.zero) variableIndex pol hp).1
    (fun j c h=>⟨signed_code_bound3331 A P _ _ _ _ h,hCode j c h⟩) hcat

#print axioms tokenInside3451
#print axioms concatenatedCodes3451
#print axioms concatenatedHead3451
#print axioms concatenatedUnitVal3451
end ATG.PAResearch.Z3451
