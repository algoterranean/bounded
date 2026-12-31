import EmitSyntax3331
namespace ATG.PAResearch.Z3331
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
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

-- Free i,N,V,n,pol; bind t,c,off. Physical index i=3t+off.
def emitMap3331:TS
  | 0=>.var 1 | 1=>.var 2 | 2=>.var 4 | 3=>.var 5 | 4=>.var 6 | _=>.var 7

def emitD3331:DFormula:=
  .ex (.ex (.ex (dand
    (dand (.eq (.var 3) (.add (.mul (nTerm3101 3) (.var 2)) (.var 0)))
          (dle (.var 0) (nTerm3101 2)))
    (dand (substF emitMap3331 streamExactD3331) (codeBitD3101 (.var 1) (.var 0))))))

def emitEnv3331(i N V n pol:A.α):A.Env:=Arithmetic.push i (Arithmetic.push N (Arithmetic.push V (Arithmetic.push n (fun _=>pol))))

include P in
theorem emitD_exact3331(i N V n pol:A.α):
    feval E (emitEnv3331 A i N V n pol) emitD3331↔
      ∃t c off,i=A.add (A.mul (nv M 3) t) off∧leP A off (nv M 2)∧
        appendStream3331 (GlobalRawCode M V N) (SignedUnit3331 M n pol) N t c∧MCodeBit M c off:=by
  unfold emitD3331
  change (∃t c off,feval E (Arithmetic.push off (Arithmetic.push c (Arithmetic.push t (emitEnv3331 A i N V n pol)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.substF_eval,codeBitDExact3101 A P]
  have hm(t c off:A.α):Arithmetic.envT E (Arithmetic.push off (Arithmetic.push c (Arithmetic.push t (emitEnv3331 A i N V n pol)))) emitMap3331=streamEnv3331 A c t N V n pol:=by
    funext j;rcases j with _|_|_|_|_|j <;> rfl
  simp only [hm,streamD_exact3331 A P]
  simp only [Arithmetic.feval,Arithmetic.teval,nTermEval3101 A P,numNV3085 A P,emitEnv3331,Arithmetic.push]
  change (∃ t c off, (i=A.add (A.mul (num M 3) t) off∧leP A off (num M 2))∧
    appendStream3331 (GlobalRawCode M V N) (SignedUnit3331 M n pol) N t c∧MCodeBit M c off)↔_
  constructor
  · rintro ⟨t,c,off,⟨hi,ho⟩,hs,hb⟩
    exact ⟨t,c,off,hi,ho,hs,hb⟩
  · rintro ⟨t,c,off,hi,ho,hs,hb⟩
    exact ⟨t,c,off,⟨hi,ho⟩,hs,hb⟩

include P in
theorem signed_code_bound3331(n pol j c:A.α)(h:SignedUnit3331 M n pol j c):
    leP A c (nv M 5):=by
  rcases h with ⟨_,rfl⟩|⟨off,_,h⟩|⟨_,rfl⟩
  · exact (B).B9 _
  · rcases h with ⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩|⟨_,_,rfl⟩|⟨_,rfl⟩
    all_goals exact nv_le B _ _ (by decide)
  · rw [←nv_one B HV (fun _=>A.zero)]
    exact nv_le B _ _ (by decide)

include P in
theorem physical_emit3331(V N n pol:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M V N) N)
    (hp:pol=A.zero∨pol=oneA A):
    ∃W,RawHead3331 W (A.add N (A.add n (nv M 5)))∧
      ∀j c,GlobalRawCode M W (A.add N (A.add n (nv M 5))) j c↔
       appendStream3331 (GlobalRawCode M V N) (SignedUnit3331 M n pol) N j c:=by
  let L:=A.add n (nv M 5)
  let T:=A.add N L
  let S:=appendStream3331 (GlobalRawCode M V N) (SignedUnit3331 M n pol) N
  have hu:=signedUnitGrammar3331 B HV (fun _=>A.zero) n pol hp
  have hb:=append_block3331 B HV (fun _=>A.zero) _ _ _ _ hg.1 hu.1
  let ρ:A.Env:=Arithmetic.push N (Arithmetic.push V (Arithmetic.push n (fun _=>pol)))
  obtain ⟨W,hW,hbits,hmark⟩:=actual_marked_comprehension A P emitD3331 (A.mul (nv M 3) T) ρ
  refine ⟨W,⟨?_,hmark⟩,?_⟩
  · rw [actual_suc A P];exact hW
  intro j c
  have hcBound (j c:A.α): S j c→(M).le c (nv M 5):=by
    rintro (h|⟨k,_,h⟩)
    · exact h.2.1
    · exact signed_code_bound3331 A P n pol k c h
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
      (hbits _ ((strictPA3085 A P _ _).mp hlt)).trans (emitD_exact3331 A P _ _ _ _ _)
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

#print axioms emitD_exact3331
#print axioms signed_code_bound3331
#print axioms physical_emit3331
end ATG.PAResearch.Z3331
