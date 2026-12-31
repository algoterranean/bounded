import FlipBits3473
import CallInductOut3471
namespace ATG.PAResearch.A3473
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3377
open ATG.PAResearch.D3356 ATG.PAResearch.Z3459 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3471
open ATG.PAResearch.A3425 ATG.PAResearch.A3433
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

include P in
theorem s3Add3473(x:A.α):s3 A x=A.add x (num M 3):=by
 unfold s3
 rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0,(C).addS,(C).addS,(C).addS]
 rw [show num M 0=A.zero from rfl,(C).add0]
include P in
theorem time3Next3473(start j:A.α):
 s3 A (A.add start (A.mul (num M 3) j))=A.add start (A.mul (num M 3) (A.succ j)):=by
 rw [s3Add3473 A P,(C).mulS,add_assoc A C]

include P in
theorem reverseOneStroke3473(ρ:A.Env)(q b n T i e W F mx K U r B out p v:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (s3 A i) T)(ho:leP A out T)
 (hp:ltP A p (A.succ v))(hu:UnitWord3459 A P v A.zero B)
 (hf:ClearFrame A P q b n T i (num M 57) (A.succ n) (pos3473 A P mx K (A.succ p) 5) mx K U r (unitLength3459 A P v) B out W):
 ClearFrame A P q b n T (s3 A i) (num M 57) (A.succ n) (pos3473 A P mx K p 5) mx K U r (unitLength3459 A P v) B out W:=by
 have h0:=readStroke3473 A P mx K U r B p v 0 (by decide) hp hu
 have h1:=readStroke3473 A P mx K U r B p v 1 (by decide) hp hu
 have h2:=readStroke3473 A P mx K U r B p v 2 (by decide) hp hu
 simp at h0 h1 h2
 rw [posSucc3473 A P mx K p 5] at h0
 rw [posSucc3473 A P mx K p 6,posSucc3473 A P mx K p 5] at h1
 rw [pos3_3473 A P mx K p 5] at h2
 rw [posNext3473 A P mx K p 5,pos3_3473 A P mx K p 5] at hf
 exact revStroke3473 A P ρ q b n T i e W F mx K U r _ B out _ ctx hEnd ho h2 h1 h0 hf

-- Reuse literal ClearFrame syntax under ordinary PA induction.
-- Free [j,c,q,b,n,T,start,mx,K,U,r,a,B,out,W], existential remaining h.
def revAllMap3473:TS:=fun j=>match j with
 |0=>.var 3|1=>.var 4|2=>.var 5|3=>.var 6|4=>.add (.var 7) (.mul (coeffT3356 3) (.var 1))
 |5=>coeffT3356 57|6=>.succ (.var 5)
 |7=>.add (.add (.succ (.succ (.var 8))) (.var 9)) (.add (.mul (coeffT3356 3) (.var 0)) (coeffT3356 5))
 |8=>.var 8|9=>.var 9|10=>.var 10|11=>.var 11|12=>.var 12|13=>.var 13|14=>.var 14|_=>.var 15
def revAllD3473:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF revAllMap3473 clearFrameD3455)))
def RevCore3473(j c q b n T start mx K U r a B out W:A.α):Prop:=
 ∃h,A.add j h=c∧ClearFrame A P q b n T (A.add start (A.mul (num M 3) j)) (num M 57) (A.succ n)
     (pos3473 A P mx K h 5) mx K U r a B out W
include P in
theorem revAllExact3473(j c q b n T start mx K U r a B out W:A.α):
 feval E (Arithmetic.push j (callOutEnv3471 A c q b n T start mx K U r a B out W)) revAllD3473↔
 (leP A j c→RevCore3473 A P j c q b n T start mx K U r a B out W):=by
 unfold revAllD3473 RevCore3473
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push j (callOutEnv3471 A c q b n T start mx K U r a B out W))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl;apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,clearFrameExact3455]
 simp only [revAllMap3473,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,pos3473,off3473,appendBase3447,queryBase3431]
 rfl

include P in
theorem reverseStrokeAll3473(ρ:A.Env)(q b n T start e W F mx K U r B out v:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start (A.mul (num M 3) (A.succ v))) T)
 (ho:leP A out T)(hu:UnitWord3459 A P v A.zero B)
 (hf:ClearFrame A P q b n T start (num M 57) (A.succ n) (pos3473 A P mx K (A.succ v) 5) mx K U r (unitLength3459 A P v) B out W):
 ∀j,leP A j (A.succ v)→RevCore3473 A P j (A.succ v) q b n T start mx K U r (unitLength3459 A P v) B out W:=by
 let c:=A.succ v
 let a:=unitLength3459 A P v
 let η:=callOutEnv3471 A c q b n T start mx K U r a B out W
 have hb:feval E (Arithmetic.push A.zero η) revAllD3473:=
   (revAllExact3473 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>⟨c,zero_add A C _,by rw [(C).mul0,(C).add0];exact hf⟩)
 have hs(j:A.α)(hprev:feval E (Arithmetic.push j η) revAllD3473):feval E (Arithmetic.push (A.succ j) η) revAllD3473:=by
   apply (revAllExact3473 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hj
   have hlt:ltP A j c:=(succ_le_lt A C _ _).mp hj
   have ht:leP A (s3 A (A.add start (A.mul (num M 3) j))) T:=by
     rw [time3Next3473 A P]
     exact le_trans A C _ _ _ (add_mono_left A C _ _ _ (mul_mono_left A C _ _ _ hj)) hEnd
   obtain ⟨old,hold,hFrame⟩:=(revAllExact3473 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt)
   obtain ⟨p,hp⟩:=hlt
   have he:old=A.succ p:=add_cancel_left A C _ _ j (hold.trans hp.symm)
   subst old
   have hpL:ltP A p c:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (by rw [←hold];exact add_ge_right A C _ _)
   have hn:=reverseOneStroke3473 A P ρ q b n T (A.add start (A.mul (num M 3) j)) e W F mx K U r B out p v ctx ht ho hpL hu hFrame
   rw [time3Next3473 A P] at hn
   refine ⟨p,?_,hn⟩
   rw [succ_add A C,←(C).addS];exact hold
 intro j hj
 exact (revAllExact3473 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C revAllD3473 η hb hs j) hj

include P in
theorem reverseStrokeExit3473(ρ:A.Env)(q b n T start e W F mx K U r B out v:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start (A.mul (num M 3) (A.succ v))) T)
 (ho:leP A out T)(hu:UnitWord3459 A P v A.zero B)
 (hf:ClearFrame A P q b n T start (num M 57) (A.succ n) (pos3473 A P mx K (A.succ v) 5) mx K U r (unitLength3459 A P v) B out W):
 ClearFrame A P q b n T (A.add start (A.mul (num M 3) (A.succ v))) (num M 57) (A.succ n)
 (pos3473 A P mx K A.zero 5) mx K U r (unitLength3459 A P v) B out W:=by
 obtain ⟨old,hold,hFrame⟩:=reverseStrokeAll3473 A P ρ q b n T start e W F mx K U r B out v ctx hEnd ho hu hf _ (le_refl A C _)
 have he:old=A.zero:=add_cancel_left A C _ _ _ (hold.trans ((C).add0 _).symm)
 subst old;exact hFrame

#print axioms time3Next3473
#print axioms reverseOneStroke3473
#print axioms revAllExact3473
#print axioms reverseStrokeAll3473
#print axioms reverseStrokeExit3473
end ATG.PAResearch.A3473
