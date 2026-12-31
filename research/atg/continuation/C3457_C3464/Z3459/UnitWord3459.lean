import UnitGrammar3451
namespace ATG.PAResearch.Z3459
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.A3377 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "HV" => literalPAV03205 A P
local notation "BF" => basic_facts M HV (fun _=>A.zero)

-- The actual internal length pays every token, including each unary
-- name stroke. A bit or token must never be fabricated by arithmetic
-- on the variable index without producing the corresponding raw word.
noncomputable def unitTokens3459(v:A.α):A.α:=A.add v (nv M 5)
noncomputable def unitLength3459(v:A.α):A.α:=A.mul (nv M 3) (unitTokens3459 A P v)
def UnitWord3459(v pol B:A.α):Prop:=
  (M).length B=A.succ (unitLength3459 A P v)∧
  (M).bit (unitLength3459 A P v) B∧
  ∀j c,GlobalRawCode M B (unitTokens3459 A P v) j c↔SignedUnit3331 M v pol j c

include P in
theorem emptyRawCode3459(F j c:A.α):¬GlobalRawCode M F A.zero j c:=by
  intro h
  exact not_lt_zero A C _ ((strictPA3085 A P _ _).mp h.1)

include P in
theorem emptyRawGrammar3459(F:A.α):GlobalRawGrammar M (GlobalRawCode M F A.zero) A.zero:=by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j c h;exact False.elim (emptyRawCode3459 A P _ _ _ h)
  · intro j _ hj
    have h:strict M j A.zero:=by
      change strict M j (A.add A.zero A.zero) at hj
      rwa [(C).add0] at hj
    exact False.elim (not_lt_zero A C _ ((strictPA3085 A P _ _).mp h))
  · intro j c c' h _;exact False.elim (emptyRawCode3459 A P _ _ _ h)
  · intro j h;exact False.elim (not_lt_zero A C _ ((strictPA3085 A P _ _).mp h))

-- Reuse the original physical emitter on a truly empty raw block.
-- The old-code branch is impossible, so the entire marked word is
-- precisely the new signed-unit block, in an arbitrary literal PA model.
include P in
theorem actualUnitWord3459(v pol:A.α)(hp:pol=A.zero∨pol=oneA A):
    ∃B,UnitWord3459 A P v pol B:=by
  obtain ⟨B,hH,hcode⟩:=physical_emit3331 A P (oneA A) A.zero v pol
    (emptyRawGrammar3459 A P _) hp
  rw [ATG.PAResearch.L2525.zero_add A C] at hH hcode
  obtain ⟨hlen,hmark⟩:=hH
  change (M).length B=sc M (unitLength3459 A P v) at hlen
  rw [scEq3005 A P] at hlen
  refine ⟨B,hlen,hmark,?_⟩
  intro j c
  rw [unitTokens3459,hcode]
  unfold appendStream3331
  constructor
  · rintro (h|⟨t,he,ht⟩)
    · exact False.elim (emptyRawCode3459 A P _ _ _ h)
    · change j=A.add A.zero t at he
      rw [ATG.PAResearch.L2525.zero_add A C] at he
      rwa [he]
  · intro h
    exact Or.inr ⟨j,(ATG.PAResearch.L2525.zero_add A C j).symm,h⟩

include P in
theorem unitWordCode3459(v pol B j c:A.α)(h:UnitWord3459 A P v pol B)
    (ht:SignedUnit3331 M v pol j c):RawCodeI M B j c:=
  ((h.2.2 j c).mpr ht).2.2

-- Uniqueness of the actual emitted marked word. Every bit below its
-- marker lies in an actual 3-bit token with a unique code.
include P in
theorem unitWordUnique3459(v pol B B':A.α)(hp:pol=A.zero∨pol=oneA A)
    (h:UnitWord3459 A P v pol B)(h':UnitWord3459 A P v pol B'):B=B':=by
  apply ATG.PAResearch.D3428.markedReadbackUnique3428 A P (unitLength3459 A P v) B B' h.1 h'.1
  intro i hi
  have h3:ltP A A.zero (nv M 3):=by
    rw [numNV3085 A P];exact numeralLt A P 0 3 (by decide)
  obtain ⟨j,o,hdiv⟩:=div_exists A C i (nv M 3) h3
  obtain ⟨he,ho⟩:=hdiv
  have hj:ltP A j (unitTokens3459 A P v):=by
    by_contra hn
    have hle:=mul_mono_left A C _ _ (nv M 3) (not_lt_le A C _ _ hn)
    have hge:leP A (A.mul (nv M 3) j) i:=by rw [he];exact add_ge_left A _ _
    exact lt_not_le A C _ _ hi (le_trans A C _ _ _ hle hge)
  have ho':leP A o (nv M 2):=by
    rw [numNV3085 A P] at ho
    rw [numNV3085 A P]
    exact (lt_succ_le A C _ _).mp (by rw [←numSucc2973 A P 2];exact ho)
  have hu:=signedUnitGrammar3331 BF HV (fun _=>A.zero) v pol hp
  obtain ⟨c,hc⟩:=hu.1.2.1 j ((BF).B9 _) (by
    have ht:strict M j (unitTokens3459 A P v):=(strictPA3085 A P _ _).mpr hj
    change strict M j (A.add A.zero (unitTokens3459 A P v))
    rw [ATG.PAResearch.L2525.zero_add A C]
    exact ht)
  rw [he]
  exact (unitWordCode3459 A P v pol B j c h hc o ho').trans
    (unitWordCode3459 A P v pol B' j c h' hc o ho').symm

#print axioms emptyRawCode3459
#print axioms emptyRawGrammar3459
#print axioms actualUnitWord3459
#print axioms unitWordCode3459
#print axioms unitWordUnique3459
end ATG.PAResearch.Z3459
