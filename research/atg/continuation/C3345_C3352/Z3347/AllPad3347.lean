import TautModel3347
import AllPrefix3339
namespace ATG.PAResearch.Z3347
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3339
open ATG.TwoSorted PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse
open PaperI.PrefixReverse.Z3331 PaperI.PrefixReverse.Z3347
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (feval teval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "HV" => literalPAV03205 A P
local notation "B" => basic_facts M HV (fun _=>A.zero)

-- c,j. Two literal blocks: local offsets 0,1,2; respective sign 2,3.
def litBlockD3347 (base sign : Nat):DFormula:=
  .ex (dand (.eq (.var 2) (.add (nTerm3101 base) (.var 0)))
    (dor (dand (.eq (.var 0) .zero) (eqNum3101 (.var 1) sign))
      (dor (dand (dle (.succ .zero) (.var 0))
              (dand (dle (.var 0) (.succ .zero)) (eqNum3101 (.var 1) 4)))
           (dand (.eq (.var 0) (.add .zero (nTerm3101 2))) (eqNum3101 (.var 1) 5)))))

def tautD3347:DFormula:=
  dor (dand (.eq (.var 1) .zero) (.eq (.var 0) .zero))
    (dor (litBlockD3347 1 2) (dor (litBlockD3347 4 3)
      (dand (eqNum3101 (.var 1) 7) (.eq (.var 0) (.succ .zero)))))

def tautEnv3347(c j:A.α):A.Env:=Arithmetic.push c (fun _=>j)

include P in
theorem tautD_exact3347(c j:A.α):
    feval E (tautEnv3347 A c j) tautD3347↔TautLocal3347 M j c:=by
  unfold tautD3347 litBlockD3347 TautLocal3347 MLitAt
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,
    eqNumEval3101 A P, Arithmetic.feval, Arithmetic.teval,tautEnv3347,Arithmetic.push,
    numNV3085 A P,actual_suc A P,nTermEval3101 A P]
  have h1:num M 1=oneA A:=zero_add A C _
  have hzero:oneA A≠A.zero:=(C).noZero _
  have hzero' : (M).one≠(M).zero := hzero
  have hzero'' : (M).zero≠(M).one := Ne.symm hzero
  simp only [h1,hzero',hzero'',false_and,or_false,false_or,true_and]
  rfl

def tautMap3347:TS | 0=>.var 1 | _=>.var 0

def streamD3347:DFormula:=
  dor rawTokenD3101 (.ex (dand (.eq (.var 2) (.add (.var 3) (.var 0)))
    (substF tautMap3347 tautD3347)))

include P in
theorem streamD_exact3347(c t N V:A.α):
    feval E (tokenEnv3101 A c t N V) streamD3347↔
    appendStream3331 (GlobalRawCode M V N) (TautLocal3347 M) N t c:=by
  unfold streamD3347 appendStream3331
  rw [Arithmetic.dor_eval,rawTokenDExact3101 A P]
  apply or_congr Iff.rfl
  change (∃k,feval E (Arithmetic.push k (tokenEnv3101 A c t N V)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval]
  have hu(k:A.α):Arithmetic.envT E (Arithmetic.push k (tokenEnv3101 A c t N V)) tautMap3347=tautEnv3347 A c k:=by
    funext i;rcases i with _|i <;> rfl
  simp only [hu,tautD_exact3347 A P]
  rfl

-- Free i,N,V; bind t,c,off. Physical index i=3t+off.
def emitMap3347:TS
  | 0=>.var 1 | 1=>.var 2 | 2=>.var 4 | _=>.var 5

def emitD3347:DFormula:=
  .ex (.ex (.ex (dand
    (dand (.eq (.var 3) (.add (.mul (nTerm3101 3) (.var 2)) (.var 0)))
          (dle (.var 0) (nTerm3101 2)))
    (dand (substF emitMap3347 streamD3347) (codeBitD3101 (.var 1) (.var 0))))))

def emitEnv3347(i N V:A.α):A.Env:=Arithmetic.push i (Arithmetic.push N (fun _=>V))

include P in
theorem emitD_exact3347(i N V:A.α):
    feval E (emitEnv3347 A i N V) emitD3347↔
      ∃t c off,i=A.add (A.mul (nv M 3) t) off∧leP A off (nv M 2)∧
        appendStream3331 (GlobalRawCode M V N) (TautLocal3347 M) N t c∧MCodeBit M c off:=by
  unfold emitD3347
  change (∃t c off,feval E (Arithmetic.push off (Arithmetic.push c (Arithmetic.push t (emitEnv3347 A i N V)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.substF_eval,codeBitDExact3101 A P]
  have hm(t c off:A.α):Arithmetic.envT E (Arithmetic.push off (Arithmetic.push c (Arithmetic.push t (emitEnv3347 A i N V)))) emitMap3347=tokenEnv3101 A c t N V:=by
    funext j;rcases j with _|_|_|j <;> rfl
  simp only [hm,streamD_exact3347 A P]
  simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P,numNV3085 A P,emitEnv3347,Arithmetic.push]
  change (∃ t c off, (i=A.add (A.mul (num M 3) t) off∧leP A off (num M 2))∧
    appendStream3331 (GlobalRawCode M V N) (TautLocal3347 M) N t c∧MCodeBit M c off)↔_
  constructor
  · rintro ⟨t,c,off,⟨hi,ho⟩,hs,hb⟩
    exact ⟨t,c,off,hi,ho,hs,hb⟩
  · rintro ⟨t,c,off,hi,ho,hs,hb⟩
    exact ⟨t,c,off,⟨hi,ho⟩,hs,hb⟩

include P in
theorem physical_taut_emit3347(V N:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M V N) N):
    ∃W,@RawHead3331 M W (A.add N (nv M 8))∧
      ∀j c,GlobalRawCode M W (A.add N (nv M 8)) j c↔
       appendStream3331 (GlobalRawCode M V N) (TautLocal3347 M) N j c:=by
  let L:=nv M 8
  let T:=A.add N L
  let S:=appendStream3331 (GlobalRawCode M V N) (TautLocal3347 M) N
  have hu:=taut_grammar3347 B HV (fun _=>A.zero)
  have hb:=append_block3331 B HV (fun _=>A.zero) _ _ _ _ hg.1 hu.1
  let ρ:A.Env:=Arithmetic.push N (fun _=>V)
  obtain ⟨W,hW,hbits,hmark⟩:=actual_marked_comprehension A P emitD3347 (A.mul (nv M 3) T) ρ
  refine ⟨W,⟨?_,hmark⟩,?_⟩
  · rw [actual_suc A P];exact hW
  intro j c
  have hcBound (j c:A.α): S j c→(M).le c (nv M 5):=by
    rintro (h|⟨k,_,h⟩)
    · exact h.2.1
    · exact taut_code_bound3347 B HV (fun _=>A.zero) k c h
  have emitExact(j c:A.α)(hs:S j c):RawCodeI M W j c:=by
    intro off hoff
    have hj:strict M j T:=by simpa [zero_add B HV (fun _=>A.zero)] using (hb.1 j c hs).2
    have hoff3:strict M off (nv M 3):=by
      have he:(nv M 3)=suc M (nv M 2):=by rw [suc,←nv_one B HV (fun _=>A.zero),nv_add B]
      rw [he];exact ((B).B11 _ _).mp hoff
    have hlt:strict M (A.add (A.mul (nv M 3) j) off) (A.mul (nv M 3) T):=by
      change strict M ((M).add ((M).mul (nv M 3) j) off) ((M).mul (nv M 3) T)
      rw [mul_comm B HV (fun _=>A.zero) (nv M 3) j,mul_comm B HV (fun _=>A.zero) (nv M 3) T]
      exact strict_le_trans B HV (fun _=>A.zero) _ _ _
        (rect_inside_general B HV (fun _=>A.zero) j j off (nv M 3) (le_refl B _) hoff3)
        (mul_mono B HV (fun _=>A.zero) _ _ _ (suc_le_of_strict B _ _ hj))
    have hread:((M).bit (A.add (A.mul (nv M 3) j) off) W↔
        ∃t k o,A.add (A.mul (nv M 3) j) off=A.add (A.mul (nv M 3) t) o∧
          leP A o (nv M 2)∧S t k∧MCodeBit M k o):=
      (hbits _ ((strictPA3085 A P _ _).mp hlt)).trans (emitD_exact3347 A P _ _ _)
    change ((M).bit (A.add (A.mul (nv M 3) j) off) W↔MCodeBit M c off)
    rw [hread]
    constructor
    · rintro ⟨t,k,o,he,ho,hst,hcode⟩
      have ho3:strict M o (nv M 3):=by
        have he':(nv M 3)=suc M (nv M 2):=by rw [suc,←nv_one B HV (fun _=>A.zero),nv_add B]
        rw [he'];exact ((B).B11 _ _).mp ho
      change (M).add ((M).mul (nv M 3) j) off=(M).add ((M).mul (nv M 3) t) o at he
      rw [mul_comm B HV (fun _=>A.zero) (nv M 3) j,mul_comm B HV (fun _=>A.zero) (nv M 3) t] at he
      obtain ⟨rfl,rfl⟩:=rect_unique_general B HV (fun _=>A.zero) _ _ _ _ _ hoff3 ho3 he
      have hck:=hb.2.2 _ _ _ hs hst
      rwa [←hck] at hcode
    · intro hcode
      exact ⟨j,c,off,rfl,hoff,hs,hcode⟩
  constructor
  · rintro ⟨hj,hc,hr⟩
    obtain ⟨k,hk⟩:=hb.2.1 j ((B).B9 _) (by simpa [zero_add B HV (fun _=>A.zero)] using hj)
    have he:=rawCode_uniqueI B HV (fun _=>A.zero) W j c k hc (hcBound j k hk) hr (emitExact j k hk)
    rwa [he]
  · intro hs
    exact ⟨by simpa [zero_add B HV (fun _=>A.zero)] using (hb.1 j c hs).2,hcBound j c hs,emitExact j c hs⟩

#print axioms tautD_exact3347
#print axioms streamD_exact3347
#print axioms emitD_exact3347
#print axioms physical_taut_emit3347
end ATG.PAResearch.Z3347

namespace ATG.PAResearch.Z3347
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3339
open ATG.TwoSorted PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse
open PaperI.PrefixReverse.Z3331 PaperI.PrefixReverse.Z3347 PaperI.ActualDecisionSyntax PaperI.PrefixVerifier PaperI.OrdinaryVerifier
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (feval teval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "HV" => literalPAV03205 A P
local notation "B" => basic_facts M HV (fun _=>A.zero)

-- Actual historical width/marker conversion, including the genuinely
-- empty original. The all-hit equivalence permits different witness widths.
include P in
theorem raw_head_len3347(F N:A.α)(h:@RawHead3331 M F N):
    (M).length F=A.succ (A.mul (num M 3) N):=by
  have hh:=h.1
  rw [actual_suc A P,numNV3085 A P] at hh
  exact hh

include P in
theorem taut_sat_step3347(F N:A.α)(hF:@RawHead3331 M F N)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N):
    ∃W,@RawHead3331 M W (A.add N (nv M 8))∧
      GlobalRawGrammar M (GlobalRawCode M W (A.add N (nv M 8))) (A.add N (nv M 8))∧
      (NumericSat A P W↔NumericSat A P F):=by
  obtain ⟨W,hW,he⟩:=physical_taut_emit3347 A P F N hg
  let T:=A.add N (nv M 8)
  have hEq:GlobalRawCode M W T=appendStream3331 (GlobalRawCode M F N) (TautLocal3347 M) N:=by
    funext j c;exact propext (he j c)
  have hgW:GlobalRawGrammar M (GlobalRawCode M W T) T:=by
    rw [hEq]
    exact taut_append_grammar3347 B HV (fun _=>A.zero) _ _ hg
  refine ⟨W,hW,hgW,?_⟩
  have hh(x:A.α):RawSat3165 A P W T x↔RawSat3165 A P F N x:=by
    change AllHit3331 (GlobalRawCode M W T) (fun i=>(M).bit i x)↔AllHit3331 (GlobalRawCode M F N) (fun i=>(M).bit i x)
    rw [hEq]
    exact taut_append_hits3347 B HV (fun _=>A.zero) _ _ _ hg
  constructor
  · intro h
    obtain ⟨x,_,hx⟩:=rawFromActualVal3205 A P W T (raw_head_len3347 A P W T hW) h
    exact actualValFromRaw3205 A P F N x (raw_head_len3347 A P F N hF) ((hh x).mp hx) hg
  · intro h
    obtain ⟨x,_,hx⟩:=rawFromActualVal3205 A P F N (raw_head_len3347 A P F N hF) h
    exact actualValFromRaw3205 A P W T x (raw_head_len3347 A P W T hW) ((hh x).mpr hx) hgW

-- A marked satisfiable historical word necessarily has valid grammar.
-- Covers width-zero/empty formula: it is not a malformed SAT exception.
include P in
theorem sat_raw_valid3347(F:A.α)(hs:NumericSat A P F):RawValidI M F:=by
  obtain ⟨w,hw⟩:=hs
  have h:Eval M (fun _=>A.zero) (rawInputs M F w) ordinaryRawVerifierFormula:=
    (rawCheck_exact A P F w).mp hw
  rcases h with h|he
  · obtain ⟨N,hN⟩:=(actualRawVerifierFormula_semI (basic_facts M HV (rawInputs M F w)) HV (rawInputs M F w) _).mp h
    exact ⟨N,hN.1,hN.2.1,hN.2.2.1⟩
  · change (M).length F=oneA A∧(M).bit A.zero F∧(M).length w=oneA A∧(M).bit A.zero w at he
    refine ⟨A.zero,?_,?_,?_⟩
    · rw [actual_suc A P]
      change (M).length F=A.succ (A.mul (nv M 3) A.zero)
      rw [(C).mul0];exact he.1
    · change (M).bit (A.mul (nv M 3) A.zero) F
      rw [(C).mul0];exact he.2.1
    · have no (j:A.α)(h:strict M j A.zero):False:=not_lt_zero A C _ ((strictPA3085 A P _ _).mp h)
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · intro j c hj;exact False.elim (no j hj.1)
      · intro j hlo hj;have hj':strict M j A.zero:=by simpa [zero_add B HV (fun _=>A.zero)] using hj
        exact False.elim (no j hj')
      · intro j c d hj hd;exact False.elim (no j hj.1)
      · intro j hj;exact False.elim (no j hj)

def satD3347(z:PATerm):DFormula:=.ex (checkD3339 (liftT z) (.var 0))
include P in
theorem satD_exact3347(ρ:A.Env)(z:PATerm):
    feval E ρ (satD3347 z)↔NumericSat A P (teval E ρ z):=by
  unfold satD3347 NumericSat
  change (∃a,feval E (Arithmetic.push a ρ) (checkD3339 _ _))↔_
  simp only [checkD_exact3339 A P,Arithmetic.liftT_eval]
  rfl

def PadPacket3347(F N k W:A.α):Prop:=
  @RawHead3331 M W (A.add N (A.mul (num M 8) k))∧
  GlobalRawGrammar M (GlobalRawCode M W (A.add N (A.mul (num M 8) k))) (A.add N (A.mul (num M 8) k))∧
  (NumericSat A P W↔NumericSat A P F)

-- Free [k,F,N]; bind W, old formula remains original throughout.
def tokenCountTerm3347:PATerm:=.add (.var 3) (.mul (nTerm3101 8) (.var 1))
def padD3347:DFormula:=
  .ex (dand (headD3339 (.var 0) tokenCountTerm3347)
    (dand (validD3339 (.var 0)) (iff3101 (satD3347 (.var 0)) (satD3347 (.var 2)))))

def padEnv3347(k F N:A.α):A.Env:=Arithmetic.push k (Arithmetic.push F (fun _=>N))

include P in
theorem padD_exact3347(k F N:A.α):
    feval E (padEnv3347 A k F N) padD3347↔∃W,PadPacket3347 A P F N k W:=by
  unfold padD3347 PadPacket3347
  change (∃W,feval E (Arithmetic.push W (padEnv3347 A k F N)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,headD_exact3339 A P,validD_exact3339 A P]
  have ht(W:A.α):teval E (Arithmetic.push W (padEnv3347 A k F N)) tokenCountTerm3347=
      A.add N (A.mul (num M 8) k):=by
    unfold tokenCountTerm3347;change A.add N (A.mul (teval E _ (nTerm3101 8)) k)=_
    rw [nTermEval3101 A P]
  simp only [ht]
  have hb(W:A.α):feval E (Arithmetic.push W (padEnv3347 A k F N)) (iff3101 (satD3347 (.var 0)) (satD3347 (.var 2)))↔
      (NumericSat A P W↔NumericSat A P F):=by
    unfold iff3101
    rw [Arithmetic.dand_eval]
    change ((feval E _ (satD3347 (.var 0))→feval E _ (satD3347 (.var 2)))∧
      (feval E _ (satD3347 (.var 2))→feval E _ (satD3347 (.var 0))))↔_
    simp only [satD_exact3347 A P]
    exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  constructor
  · rintro ⟨W,h0,hv,hb'⟩
    exact ⟨W,h0,(validRaw_at3339 A P _ _ h0).mp hv,(hb W).mp hb'⟩
  · rintro ⟨W,h0,hg,hb'⟩
    exact ⟨W,h0,(validRaw_at3339 A P _ _ h0).mpr hg,(hb W).mpr hb'⟩

include P in
theorem pad_iterate3347(F N k:A.α)(hF:@RawHead3331 M F N)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N):
    ∃W,PadPacket3347 A P F N k W:=by
  let ρ:A.Env:=Arithmetic.push F (fun _=>N)
  have hb:feval E (Arithmetic.push A.zero ρ) padD3347:=by
    apply (padD_exact3347 A P _ F N).mpr
    refine ⟨F,?_⟩
    unfold PadPacket3347
    rw [(C).mul0,(C).add0]
    exact ⟨hF,hg,Iff.rfl⟩
  have hs(j:A.α)(hj:feval E (Arithmetic.push j ρ) padD3347):
    feval E (Arithmetic.push (A.succ j) ρ) padD3347:=by
    obtain ⟨W,h0,hgW,hSat⟩:=(padD_exact3347 A P j F N).mp hj
    obtain ⟨V,hV,hgV,hSatV⟩:=taut_sat_step3347 A P W (A.add N (A.mul (num M 8) j)) h0 hgW
    apply (padD_exact3347 A P _ F N).mpr
    refine ⟨V,?_⟩
    unfold PadPacket3347
    rw [(C).mulS,←ATG.PAResearch.L2525.add_assoc A C,←numNV3085 A P]
    exact ⟨hV,hgV,hSatV.trans hSat⟩
  exact (padD_exact3347 A P k F N).mp (expanded_induction A C padD3347 ρ hb hs k)

-- Exact raw marked-length increment, 3 bits per token × 8 tokens per clause.
include P in
theorem pad_length3347(F N k W:A.α)(hF:@RawHead3331 M F N)(hW:PadPacket3347 A P F N k W):
    (M).length W=A.add ((M).length F) (A.mul (num M 24) k):=by
  rw [raw_head_len3347 A P _ _ hW.1,raw_head_len3347 A P _ _ hF]
  rw [ATG.PAResearch.L2525.mul_add A C,←ATG.PAResearch.L2525.mul_assoc A C]
  have h:A.mul (num M 3) (num M 8)=num M 24:=by
    rw [←numNV3085 A P,←numNV3085 A P,←numNV3085 A P]
    exact nv_mul B 3 8
  rw [h,ATG.PAResearch.L2525.succ_add A C]

include P in
theorem pad_raw_valid3347(F k:A.α)(hF:RawValidI M F):
    ∃W,RawValidI M W∧(M).length W=A.add ((M).length F) (A.mul (num M 24) k)∧
      (NumericSat A P W↔NumericSat A P F):=by
  obtain ⟨N,hl,hm,hg⟩:=hF
  obtain ⟨W,hW⟩:=pad_iterate3347 A P F N k ⟨hl,hm⟩ hg
  exact ⟨W,⟨_,hW.1.1,hW.1.2,hW.2.1⟩,pad_length3347 A P F N k W ⟨hl,hm⟩ hW,hW.2.2⟩

#print axioms raw_head_len3347
#print axioms taut_sat_step3347
#print axioms sat_raw_valid3347
#print axioms satD_exact3347
#print axioms padD_exact3347
#print axioms pad_iterate3347
#print axioms pad_length3347
#print axioms pad_raw_valid3347
end ATG.PAResearch.Z3347
