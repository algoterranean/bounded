import ReturnTime3479
import FlipPosition3473
import UnitChild3459
import OutputPrefixInduct3463
namespace ATG.PAResearch.ROOT3479
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3459 ATG.PAResearch.A3473 ATG.PAResearch.Z3475
open ATG.PAResearch.A3409 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.PAResearch.Z3443 ATG.PAResearch.Z3331
open ATG.PAResearch.Z3379
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem flipPositionExact3479(start K v:A.α):
 flipPositionTime3473 A P start K v=
 A.add start (A.add K (A.add (A.mul (A.succ v) (num M 6)) (num M 26))):=by
 letI : Std.Associative A.add := ⟨add_assoc A C⟩
 letI : Std.Commutative A.add := ⟨add_comm A C⟩
 have h26:num M 26=A.add (num M 14) (A.add (num M 3) (A.add (num M 3) (A.add (num M 3) (num M 3)))):=by
   rw [←numAdd2973 A P,←numAdd2973 A P,←numAdd2973 A P,←numAdd2973 A P]
 have h14:num M 14=A.succ (A.succ (A.succ (num M 11))):=by
   rw [←numSucc2973 A P,←numSucc2973 A P,←numSucc2973 A P]
 have h6:num M 6=A.add (num M 3) (num M 3):=numAdd2973 A P 3 3
 unfold flipPositionTime3473 revSeekTime3473 tokenTime3473 off3473
 rw [sweepTimeExact3479 A P]
 simp only [s3Add3473 A P]
 rw [h26,h14,h6,mul_add A C]
 simp only [mul_comm A C (A.succ v) (num M 3),succ_add A C,(C).addS]
 ac_rfl

noncomputable def fullReturnTime3479(start K v:A.α):A.α:=
 positiveReturnTime3475 A P (flipPositionTime3473 A P start K v) K

include P in
theorem fullReturnTimeExact3479(start K v:A.α):
 fullReturnTime3479 A P start K v=A.add start (flipElapsed3479 A P K (A.succ v)):=by
 letI : Std.Associative A.add := ⟨add_assoc A C⟩
 letI : Std.Commutative A.add := ⟨add_comm A C⟩
 have htwo:A.mul K (num M 2)=A.add K K:=by
   rw [numSucc2973 A P 1,(C).mulS,numSucc2973 A P 0,(C).mulS,show num M 0=A.zero from rfl,(C).mul0,zero_add A C]
 unfold fullReturnTime3479 flipElapsed3479
 rw [positiveTimeExact3479 A P,flipPositionExact3479 A P,htwo,numAdd2973 A P 26 7]
 ac_rfl

include P in
theorem fullReturnedChild3479(ρ:A.Env)(q b n T start e W F mx K U B0 N v cap r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hr:leP A r mx)(hout:leP A out T)
 (hEnd:leP A (fullReturnTime3479 A P start K v) T)
 (hK:K=A.mul (nv M 3) N)(hU:@RawHead3331 M U N)
 (hg:GlobalRawGrammar M (GlobalRawCode M U N) N)(hcap:MaxName3331 (GlobalRawCode M U N) cap)
 (hv:leP A v cap)(hB0:UnitWord3459 A P v A.zero B0)
 (hpay:leP A (A.add (appendBase3447 A mx K) (unitLength3459 A P v)) T)
 (hf:ClearFrame A P q b n T start (num M 24) (A.succ n) (A.succ mx) mx K U r (unitLength3459 A P v) B0 out W):
 let row:=fullReturnTime3479 A P start K v
 let K':=A.add K (unitLength3459 A P v)
 let N':=A.add N (unitTokens3459 A P v)
 ∃B1 U1,UnitWord3459 A P v (oneA A) B1∧MarkedConcat3443 A P K (unitLength3459 A P v) U B1 U1∧
   ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx K' U1 r (A.succ out) W∧
   @RawHead3331 M U1 N'∧GlobalRawGrammar M (GlobalRawCode M U1 N') N'∧
   MaxName3331 (GlobalRawCode M U1 N') cap∧
   (∀a,GlobalRawVerifier M U1 a N'↔GlobalRawVerifier M U a N∧(M).bit v a)∧
   leP A (A.succ out) T∧(M).bit (sOutBit M q b n T row out) W∧
   (∀j,ltP A j out→((M).bit (sOutBit M q b n T start j) W↔(M).bit (sOutBit M q b n T row j) W)):=by
 let posTime:=flipPositionTime3473 A P start K v
 have hpos:leP A posTime T:=by
   unfold fullReturnTime3479 at hEnd
   rw [positiveTimeExact3479 A P] at hEnd
   exact le_trans A C _ _ _ (add_ge_left A _ _) hEnd
 have hp:=actualFlipPosition3473 A P ρ q b n T start e W F mx K U r B0 out v ctx hpos hout hr hB0 hf
 obtain ⟨U0,_,hcat,hReb,_,_,_,_,_⟩:=clearUnitChild3459 A P q b n T posTime (num M 26) (A.succ n)
     (A.add (queryBase3431 A mx) (A.add K (num M 5))) mx K N U r v A.zero B0 out W cap
     hK hU hg hcap (Or.inl rfl) hv hr hB0 hpay hp
 obtain ⟨B1,U1,hB1,hcat1,hframe,hhead,hg1,hcap1,hval,hout1,hbit,_⟩:=
   actualPositiveReturn3475 A P ρ q b n T posTime e W F mx K U U0 B0 N v cap r out ctx hr hout hEnd hK hU hg hcap hv hB0 hcat hReb
 have htime:=fullReturnTimeExact3479 A P start K v
 have hpaytime:leP A (A.add start (flipElapsed3479 A P K (A.succ v))) T:=htime ▸ hEnd
 obtain ⟨_,_,_,_,hkeep⟩:=outputPrefixEnd3463 A P q b n T start out W (flipElapsed3479 A P K (A.succ v)) e F ctx.hBody hpaytime hout hf.2
 rw [←htime] at hkeep
 exact ⟨B1,U1,hB1,hcat1,hframe,hhead,hg1,hcap1,hval,hout1,hbit,hkeep⟩

#print axioms flipPositionExact3479
#print axioms fullReturnTimeExact3479
#print axioms fullReturnedChild3479
end ATG.PAResearch.ROOT3479
