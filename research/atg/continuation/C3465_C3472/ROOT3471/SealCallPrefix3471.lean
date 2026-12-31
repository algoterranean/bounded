import ActualCallOut3471
import OutputPrefixInduct3463
namespace ATG.PAResearch.ROOT3471
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def sealCallElapsed3471(c K a:A.α):A.α:=
 A.add (A.succ (A.succ c)) (A.succ (A.succ (A.add K (A.succ a))))
include P in
theorem sealCallTimeExact3471(start c K a:A.α):
 sealCallTime3471 A start c K a=A.add start (sealCallElapsed3471 A c K a):=by
 unfold sealCallTime3471 callTimeOut3471 sealWipeTime3463 sealCallElapsed3471
 have h:A.succ (A.add (A.succ start) c)=A.add start (A.succ (A.succ c)):=by
   rw [succ_add A C,←(C).addS,←(C).addS]
 rw [h,←(C).addS,←(C).addS,add_assoc A C]
include P in
theorem actualSealCallPrefix3471(ρ:A.Env)(q b n T start e W F mx K U c r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (sealCallTime3471 A start c K a) T)
 (hr:leP A r mx)(ho:leP A out T)(hbit:(M).bit a B)
 (hf:AppendFrame A P q b n T start (num M 20) (A.succ n) (A.succ c) (A.add (appendBase3447 A mx K) (A.succ a)) mx K U c r (A.succ a) B A.zero out W):
 ClearFrame A P q b n T (sealCallTime3471 A start c K a) (num M 67) (A.succ n) (A.succ mx) mx K U r (A.succ a) B out W∧
 (∀j,ltP A j out→((M).bit (sOutBit M q b n T start j) W↔(M).bit (sOutBit M q b n T (sealCallTime3471 A start c K a) j) W)):=by
 have h:=actualSealCall3471 A P ρ q b n T start e W F mx K U c r a B out ctx hEnd hr ho hbit hf
 refine ⟨h,?_⟩
 have hp:leP A (A.add start (sealCallElapsed3471 A c K a)) T:=by rw [←sealCallTimeExact3471 A P];exact hEnd
 obtain ⟨_,_,_,_,hbits⟩:=outputPrefixEnd3463 A P q b n T start out W (sealCallElapsed3471 A c K a) e F ctx.hBody hp ho hf.2
 rw [sealCallTimeExact3471 A P]
 exact hbits
#print axioms sealCallTimeExact3471
#print axioms actualSealCallPrefix3471
end ATG.PAResearch.ROOT3471
