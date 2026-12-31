import ActualClause3474
import OuterCap3474
namespace ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3426 ATG.PAResearch.L3450
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

def frameMap3474(ip row q b n T origin W:PATerm):TS
 | 0 => ip
 | 1 => row
 | 4 => q
 | 5 => b
 | 6 => n
 | 7 => T
 | 8 => origin
 | 9 => W
 | _ => .zero
def frameApp3474(s:Nat)(ip row q b n T origin W:PATerm):DFormula:=
 substF (frameMap3474 ip row q b n T origin W) (clauseFrameD3450 s)

theorem frameAppExact3474(ρ:A.Env)(s:Nat)(ip row q b n T origin W:PATerm):
 feval E ρ (frameApp3474 s ip row q b n T origin W)↔
 EchoFrame3426 A P (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T)
  (teval E ρ origin) (teval E ρ row) (teval E ρ W) (N s) (teval E ρ ip) A.zero:=by
 unfold frameApp3474;rw [Arithmetic.substF_eval]
 have hm:Arithmetic.envT E ρ (frameMap3474 ip row q b n T origin W)=
   Arithmetic.push (teval E ρ ip) (Arithmetic.push (teval E ρ row) (Arithmetic.push A.zero
    (boundaryEnv3450 A A.zero (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ origin) (teval E ρ W)
      A.zero A.zero A.zero A.zero A.zero A.zero))) :=by
   funext i;rcases i with _|_|_|_|_|_|_|_|_|_|i
   all_goals simp [Arithmetic.envT,Arithmetic.teval,frameMap3474,Arithmetic.push,boundaryEnv3450] <;> try rfl
 rw [hm,clauseFrameExact3450 A P]

def outerExecEnv3474(A:Arithmetic.{0})(count a b q bits n T origin W i width F m:A.α):A.Env:=
 fun j=>if j=0 then count else if j=1 then a else if j=2 then b else if j=3 then q else if j=4 then bits else
 if j=5 then n else if j=6 then T else if j=7 then origin else if j=8 then W else if j=9 then i else
 if j=10 then width else if j=11 then F else m

-- free k and parameters; bind d & r. [r,d,k,count,a,b,q,bits,n,T,origin,W,i,width,F,m].
def outerFrameFlags3474(outside:Bool→Bool→Nat)(seen cap:Bool):DFormula:=
 dand (guard3450 seen (.neg (.eq (.var 2) .zero)))
  (dand (guard3450 cap (capPrefixApp3474 (.var 1) (.var 13) (.var 14) (.var 15)))
    (frameApp3474 (outside seen cap) (.succ (.mul (nTerm3101 3) (.var 1))) (.var 0)
      (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)))
def outerExecD3474(outside:Bool→Bool→Nat):DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
   (.ex (dand (dle (.var 0) (.add (.var 12) (.mul (nTerm3101 10) (.var 1))))
     (boolCases3450 (fun seen=>boolCases3450 (fun cap=>outerFrameFlags3474 outside seen cap)))))))

def OuterFrame3474(outside:Bool→Bool→Nat)(k d q bits n T origin W i width F m:A.α):Prop:=
 ∃r:A.α,leP A r (A.add i (A.mul (N 10) d))∧
 ∃seen cap:Bool,(seen=true↔k≠A.zero)∧(cap=true↔CapPrefix3474 A P F m d width)∧
   EchoFrame3426 A P q bits n T origin r W (N (outside seen cap)) (tokenIp3458 A P d) A.zero

theorem outerFlagsExact3474(outside:Bool→Bool→Nat)(seen cap:Bool)(r d k count a b q bits n T origin W i width F m:A.α):
 feval E (Arithmetic.push r (Arithmetic.push d (Arithmetic.push k (outerExecEnv3474 A count a b q bits n T origin W i width F m)))) (outerFrameFlags3474 outside seen cap)↔
 (seen=true↔k≠A.zero)∧(cap=true↔CapPrefix3474 A P F m d width)∧
 EchoFrame3426 A P q bits n T origin r W (N (outside seen cap)) (tokenIp3458 A P d) A.zero:=by
 unfold outerFrameFlags3474
 rw [Arithmetic.dand_eval,guardExact3450 A P,Arithmetic.dand_eval,guardExact3450 A P,capPrefixAppExact3474 A P,frameAppExact3474 A P]
 apply and_congr Iff.rfl;apply and_congr Iff.rfl
 have h:teval E (Arithmetic.push r (Arithmetic.push d (Arithmetic.push k (outerExecEnv3474 A count a b q bits n T origin W i width F m)))) (.succ (.mul (nTerm3101 3) (.var 1)))=tokenIp3458 A P d:=by
   unfold tokenIp3458
   change A.succ (A.mul (teval E _ (nTerm3101 3)) d)=_
   rw [nTermEval3101 A P,scEq3005 A P]
 rw [h];rfl

theorem outerExecExact3474(outside:Bool→Bool→Nat)(k count a b q bits n T origin W i width F m:A.α):
 feval E (Arithmetic.push k (outerExecEnv3474 A count a b q bits n T origin W i width F m)) (outerExecD3474 outside)↔
 (leP A k count→OuterFrame3474 A P outside k (beta E a b k) q bits n T origin W i width F m):=by
 unfold outerExecD3474
 change (feval E _ (dle _ _)→∃d,feval E (Arithmetic.push d (Arithmetic.push k (outerExecEnv3474 A count a b q bits n T origin W i width F m))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold OuterFrame3474
 constructor
 · rintro ⟨d,hd⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H] at hd
   change d=beta E a b k∧(∃r,feval E _ (dand _ _)) at hd
   obtain ⟨rfl,r,hr⟩:=hd
   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H] at hr
   obtain ⟨hle,hh⟩:=hr
   rw [boolCasesExact3450 A P] at hh
   obtain ⟨seen,hs⟩:=hh
   rw [boolCasesExact3450 A P] at hs
   obtain ⟨cap,hcap⟩:=hs
   exact ⟨r,by simpa only [Arithmetic.teval,nTermEval3101 A P] using hle,seen,cap,(outerFlagsExact3474 A P outside seen cap r _ k count a b q bits n T origin W i width F m).mp hcap⟩
 · rintro ⟨r,hle,seen,cap,h⟩
   refine ⟨beta E a b k,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
   refine ⟨rfl,r,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,boolCasesExact3450 A P]
   refine ⟨by simpa only [Arithmetic.teval,nTermEval3101 A P] using hle,seen,?_⟩
   rw [boolCasesExact3450 A P]
   exact ⟨cap,(outerFlagsExact3474 A P outside seen cap r _ k count a b q bits n T origin W i width F m).mpr h⟩
#print axioms frameAppExact3474
#print axioms outerFlagsExact3474
#print axioms outerExecExact3474
end ATG.PAResearch.L3474
