import LeastFormula3490
import FirstMiss3482
import OuterCap3474
namespace ATG.PAResearch.L3490
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

def HugeLiteral3490(F m t L width:A.α):Prop:=
 ∃i a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) i a p∧leP A width a
def hugeD3490:DFormula:=.ex (.ex (.ex (dand
   (literalApp3101 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 7) (.var 6))
   (dle (.var 5) (.var 1)))))
theorem hugeExact3490(F m t L width:A.α):
 feval E (capInEnv3474 A t L width F m) hugeD3490↔HugeLiteral3490 A P F m t L width:=by
 unfold hugeD3490 HugeLiteral3490
 change (∃i a p,feval E (Arithmetic.push p (Arithmetic.push a (Arithmetic.push i (capInEnv3474 A t L width F m)))) (dand _ _))↔_
 simp only [Arithmetic.dand_eval,literalAppExact3101 A P,Arithmetic.dle_eval E H];rfl
def hugeApp3490(t L width F m:PATerm):DFormula:=substF (capInMap3474 t L width F m) hugeD3490
theorem hugeAppExact3490(ρ:A.Env)(t L width F m:PATerm):
 feval E ρ (hugeApp3490 t L width F m)↔HugeLiteral3490 A P (teval E ρ F) (teval E ρ m) (teval E ρ t) (teval E ρ L) (teval E ρ width):=by
 unfold hugeApp3490;rw [Arithmetic.substF_eval]
 have hm:Arithmetic.envT E ρ (capInMap3474 t L width F m)=capInEnv3474 A (teval E ρ t) (teval E ρ L) (teval E ρ width) (teval E ρ F) (teval E ρ m):=by
   funext i;rcases i with _|_|_|_|i <;> rfl
 rw [hm,hugeExact3490 A P]

def Unsafe3490(a b F m w width j:A.α):Prop:=
 ∃L,ActualClause3474 A P F m (beta E a b j) L∧
 (¬RawHitI M (RawWindowCode M (GlobalRawCode M F m) (beta E a b j) L) (fun t=>(M).bit t w)
  ∨HugeLiteral3490 A P F m (beta E a b j) L width)
def unsafeEnv3490(A:Arithmetic.{0})(a b F m w width:A.α):A.Env:=
 fun i=>if i=0 then a else if i=1 then b else if i=2 then F else if i=3 then m else if i=4 then w else width
-- [j,a,b,F,m,w,width] bind d,L.
def unsafeD3490:DFormula:=.ex (dand (dbeta (.var 2) (.var 3) (.var 1) (.var 0))
  (.ex (dand (actualClauseD3474 (.var 1) (.var 0) (.var 6) (.var 5))
    (dor (.neg (prefixHitApp3101 (.var 0) (.var 7) (.var 1) (.var 0) (.var 6) (.var 5)))
      (hugeApp3490 (.var 1) (.var 0) (.var 8) (.var 5) (.var 6))))))

theorem unsafeExact3490(a b F m w width j:A.α):
 feval E (Arithmetic.push j (unsafeEnv3490 A a b F m w width)) unsafeD3490↔Unsafe3490 A P a b F m w width j:=by
 unfold unsafeD3490 Unsafe3490
 change (∃d,feval E (Arithmetic.push d (Arithmetic.push j (unsafeEnv3490 A a b F m w width))) (dand _ _))↔_
 simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
 change (∃d,d=beta E a b j∧(∃L,feval E (Arithmetic.push L (Arithmetic.push d (Arithmetic.push j (unsafeEnv3490 A a b F m w width)))) (dand _ _)))↔_
 constructor
 · rintro ⟨d,rfl,L,h⟩
   rw [Arithmetic.dand_eval,actualClauseExact3474 A P,Arithmetic.dor_eval,hugeAppExact3490 A P] at h
   obtain ⟨hL,hn|hh⟩:=h
   · change ¬feval E _ (prefixHitApp3101 _ _ _ _ _ _) at hn
     rw [prefixHitAppExact3101 A P] at hn
     exact ⟨L,hL,Or.inl (fun hv=>hn ((rawHitPrefix3482 A P F m _ L w).mpr hv))⟩
   · exact ⟨L,hL,Or.inr hh⟩
 · rintro ⟨L,hL,hn|hh⟩
   · refine ⟨_,rfl,L,?_⟩
     rw [Arithmetic.dand_eval,actualClauseExact3474 A P,Arithmetic.dor_eval]
     refine ⟨hL,Or.inl ?_⟩
     change ¬feval E _ (prefixHitApp3101 _ _ _ _ _ _)
     rw [prefixHitAppExact3101 A P]
     exact fun hv=>hn ((rawHitPrefix3482 A P F m _ L w).mp hv)
   · refine ⟨_,rfl,L,?_⟩
     rw [Arithmetic.dand_eval,actualClauseExact3474 A P,Arithmetic.dor_eval,hugeAppExact3490 A P]
     exact ⟨hL,Or.inr hh⟩

include P in
theorem leastUnsafe3490(a b F m w width K:A.α)(h:Unsafe3490 A P a b F m w width K):
 ∃k,leP A k K∧Unsafe3490 A P a b F m w width k∧∀j,ltP A j k→¬Unsafe3490 A P a b F m w width j:=by
 obtain ⟨k,hk,hu,hpre⟩:=leastFormula3490 A P unsafeD3490 (unsafeEnv3490 A a b F m w width) K ((unsafeExact3490 A P a b F m w width K).mpr h)
 exact ⟨k,hk,(unsafeExact3490 A P a b F m w width k).mp hu,fun j hj hh=>hpre j hj ((unsafeExact3490 A P a b F m w width j).mpr hh)⟩

#print axioms hugeExact3490
#print axioms hugeAppExact3490
#print axioms unsafeExact3490
#print axioms leastUnsafe3490
end ATG.PAResearch.L3490
