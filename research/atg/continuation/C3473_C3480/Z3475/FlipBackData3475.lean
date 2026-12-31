import FlipEmit3467
import StaticOut3463
import ReboundSyntax3475
namespace ATG.PAResearch.Z3475
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356
open ATG.PAResearch.A3433 ATG.PAResearch.ROOT3463
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

theorem flipBackDataTable3475(v:Nat)(hv:v<2):StillTable 27 0 v 27 0 v 1 0:=by
  interval_cases v <;> unfold StillTable <;> decide

include P in
theorem flipBackEcho3475(ρ:A.Env)(q b n T i e W F mx k U r out h:A.α)(v:Nat)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hv:v<2)
    (hread:ReboundV A P mx k U r (num M 1) (A.succ h)=num M v)
    (hf:ReboundFrame A P q b n T i (num M 27) (A.succ n) (A.succ h) mx k U r out W):
    ReboundFrame A P q b n T (A.succ i) (num M 27) (A.succ n) h mx k U r out W:=by
  have hh:=stillPhysicalOut A P ρ q b n T i e W F out 27 0 v 27 0 v 1 0
    (CountH A A.zero (A.succ h)) (CountH A A.zero h)
    (ReboundV A P mx k U r) (ReboundV A P mx k U r)
    ctx ht (by decide) (by decide) (by omega) (flipBackDataTable3475 v hv)
    (by simp [ReboundV,show num M 0=A.zero by rfl])
    (by simpa [CountH,nOneNe A P] using hread)
    (by simp [CountH];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
    (by simp [CountH,nOneNe A P];exact Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩)
    (by intro p hp;constructor
        · intro _;simp [ReboundV,show num M 0=A.zero by rfl]
        · intro _;rfl)
    (by intro p hp;constructor
        · intro he;subst p;simpa [CountH,nOneNe A P] using hread
        · intro _;rfl)
    hout hf
  unfold staticDestV at hh
  rw [(flipBackDataTable3475 v hv).1,if_pos (by decide:27<68),scEq3005 A P] at hh
  exact hh

-- In the actual rebound raw payload, every bit below the right marker
-- is data-trit 0/1, hence original flipBack state27 moves left.
include P in
theorem reboundRawRead3475(mx k U r i:A.α)(hr:leP A r mx)(hi:ltP A i k):
    ReboundV A P mx k U r (num M 1) (A.add (queryBase3431 A mx) i)=A.zero∨
    ReboundV A P mx k U r (num M 1) (A.add (queryBase3431 A mx) i)=num M 1:=by
  unfold ReboundV
  simp only [nOneNe A P,if_false]
  rw [countRawPayload3439 A P mx k U A.zero r i hr hi]
  split_ifs <;> simp

include P in
theorem flipBackData3475(ρ:A.Env)(q b n T i e W F mx k U r out j:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hr:leP A r mx)(hj:ltP A j k)
    (hf:ReboundFrame A P q b n T i (num M 27) (A.succ n)
      (A.add (queryBase3431 A mx) j) mx k U r out W):
    ReboundFrame A P q b n T (A.succ i) (num M 27) (A.succ n)
      (A.add (A.succ mx) j) mx k U r out W:=by
  have hread:=reboundRawRead3475 A P mx k U r j hr hj
  have he:A.add (queryBase3431 A mx) j=A.succ (A.add (A.succ mx) j):=by unfold queryBase3431;rw [succ_add A C]
  rw [he] at hf hread
  rcases hread with hh|hh
  · exact flipBackEcho3475 A P ρ q b n T i e W F mx k U r out _ 0 ctx ht hout (by decide) hh hf
  · exact flipBackEcho3475 A P ρ q b n T i e W F mx k U r out _ 1 ctx ht hout (by decide) hh hf

#print axioms flipBackDataTable3475
#print axioms flipBackEcho3475
#print axioms reboundRawRead3475
#print axioms flipBackData3475
end ATG.PAResearch.Z3475
