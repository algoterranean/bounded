import PositiveBridge3321
import StageSum3338
namespace ATG.PAResearch.ROOT3527
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L3321
open Arithmetic (feval beta)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "pw" => powRun A P

-- A single actual quotient comparison, irrespective of standardness.
include P in
theorem divLtMul3527(x m q r y:A.α)(h:DivRel A x m q r):
 ltP A q y↔ltP A x (A.mul m y):=by
 have hb:=div_bound A C x m q r h
 constructor
 · intro hq
   exact lt_le_trans A C _ _ _ hb.2 (mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hq))
 · intro hx
   by_contra hq
   exact lt_not_le A C _ _ hx (le_trans A C _ _ _ (mul_mono_left A C _ _ _ (not_lt_le A C _ _ hq)) hb.1)

def quotCmpD3527:DFormula:=
 .imp (dle (.var 0) (.var 5))
   (.all (.ex (.ex
     (dand (dbeta (.var 6) (.var 7) (.var 3) (.var 1))
       (dand (powAt (.var 5) (.var 3) (.var 0))
         (dand (.imp (dlt (.var 1) (.var 2)) (dlt (.var 4) (.mul (.var 0) (.var 2))))
           (.imp (dlt (.var 4) (.mul (.var 0) (.var 2))) (dlt (.var 1) (.var 2)))))))))
def quotEnv3527(x m a b h:A.α):A.Env:=
 fun j=>if j=0 then x else if j=1 then m else if j=2 then a else if j=3 then b else h
include P in
theorem quotCmpExact3527(k x m a b h:A.α):
 feval E (Arithmetic.push k (quotEnv3527 A x m a b h)) quotCmpD3527↔
 (leP A k h→∀y,ltP A (beta E a b k) y↔ltP A x (A.mul (pw m k) y)):=by
 unfold quotCmpD3527
 change (feval E _ (dle _ _)→∀y:A.α,∃q p:A.α,feval E
   (Arithmetic.push p (Arithmetic.push q (Arithmetic.push y (Arithmetic.push k (quotEnv3527 A x m a b h)))))
    (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 apply forall_congr';intro y
 have hp(q p:A.α):feval E
   (Arithmetic.push p (Arithmetic.push q (Arithmetic.push y (Arithmetic.push k (quotEnv3527 A x m a b h)))))
    (powAt (.var 5) (.var 3) (.var 0))↔p=pw m k:=by
   rw [feval_expanded A C,powAt_eval,powRun_graph]
   rfl
 constructor
 · rintro ⟨q,p,hp'⟩
   rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,hp,Arithmetic.dand_eval] at hp'
   change q=beta E a b k∧p=pw m k∧
     (feval E _ (.imp (dlt (.var 1) (.var 2)) (dlt (.var 4) (.mul (.var 0) (.var 2))))∧
      feval E _ (.imp (dlt (.var 4) (.mul (.var 0) (.var 2))) (dlt (.var 1) (.var 2)))) at hp'
   obtain ⟨hq,he,hl,hr⟩:=hp'
   change (feval E _ (dlt (.var 1) (.var 2))→feval E _ (dlt (.var 4) (.mul (.var 0) (.var 2)))) at hl
   change (feval E _ (dlt (.var 4) (.mul (.var 0) (.var 2)))→feval E _ (dlt (.var 1) (.var 2))) at hr
   rw [Arithmetic.dlt_eval E H,Arithmetic.dlt_eval E H] at hl hr
   change (ltP A q y→ltP A x (A.mul p y)) at hl
   change (ltP A x (A.mul p y)→ltP A q y) at hr
   rw [hq,he] at hl hr
   exact ⟨hl,hr⟩
 · intro hh
   refine ⟨beta E a b k,pw m k,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,hp,Arithmetic.dand_eval]
   refine ⟨rfl,rfl,?_,?_⟩
   · change (feval E _ (dlt (.var 1) (.var 2))→feval E _ (dlt (.var 4) (.mul (.var 0) (.var 2))))
     rw [Arithmetic.dlt_eval E H,Arithmetic.dlt_eval E H];exact hh.mp
   · change (feval E _ (dlt (.var 4) (.mul (.var 0) (.var 2)))→feval E _ (dlt (.var 1) (.var 2)))
     rw [Arithmetic.dlt_eval E H,Arithmetic.dlt_eval E H];exact hh.mpr

-- Actual represented quotient timeline: literal PA induction proves
-- exact power threshold after internally many divisions without
-- materializing the power as a unary word.
include P in
theorem iterativeQuot3527(x m a b h:A.α)
 (h0:beta E a b A.zero=x)
 (hs:∀j,ltP A j h→∃r,DivRel A (beta E a b j) m (beta E a b (A.succ j)) r):
 ∀y,ltP A (beta E a b h) y↔ltP A x (A.mul (pw m h) y):=by
 let η:=quotEnv3527 A x m a b h
 have hb:feval E (Arithmetic.push A.zero η) quotCmpD3527:=by
   apply (quotCmpExact3527 A P _ _ _ _ _ _).mpr
   intro _ y
   rw [h0,power_zero,one_mul A C]
 have step(k:A.α)(hk:feval E (Arithmetic.push k η) quotCmpD3527):
   feval E (Arithmetic.push (A.succ k) η) quotCmpD3527:=by
   apply (quotCmpExact3527 A P _ _ _ _ _ _).mpr
   intro hle y
   have hlt:ltP A k h:=(succ_le_lt A C _ _).mp hle
   obtain ⟨r,hr⟩:=hs k hlt
   rw [divLtMul3527 A P _ _ _ _ y hr,
      (quotCmpExact3527 A P _ _ _ _ _ _).mp hk (lt_le A _ _ hlt) (A.mul m y),
      power_succ]
   rw [←mul_assoc A C (pw m k) m y,mul_comm A C (pw m k) m]
 exact (quotCmpExact3527 A P _ _ _ _ _ _).mp (expanded_induction A C quotCmpD3527 η hb step h) (le_refl A C _)

-- Stage s≥2 copies exactly s−2 tally slots. Zero quotient after h
-- divisions iff s−2 < m^h, i.e. watchdog bound s≤m^h+1.
include P in
theorem floorWatchThreshold3527(x m a b h:A.α)
 (h0:beta E a b A.zero=x)
 (hs:∀j,ltP A j h→∃r,DivRel A (beta E a b j) m (beta E a b (A.succ j)) r):
 beta E a b h=A.zero↔leP A (A.succ (A.succ x)) (A.succ (pw m h)):=by
 have hh:=iterativeQuot3527 A P x m a b h h0 hs (oneA A)
 rw [show oneA A=A.succ A.zero from rfl,mul_one A C] at hh
 have hz:ltP A (beta E a b h) (A.succ A.zero)↔beta E a b h=A.zero:=by
   constructor
   · intro ht;exact le_antisymm A C _ _ ((lt_succ_le A C _ _).mp ht) (zero_le A C _)
   · intro ht;rw [ht];exact succ_pos A C _
 rw [←hz,hh]
 constructor
 · intro ht
   obtain ⟨z,hz⟩:=((succ_le_lt A C _ _).mpr ht)
   exact ⟨z,by rw [succ_add A C,hz]⟩
 · intro ht
   have hc:leP A (A.succ x) (pw m h):=by
      obtain ⟨z,hz⟩:=ht
      rw [succ_add A C] at hz
      exact ⟨z,(C).inj _ _ hz⟩
   exact (succ_le_lt A C _ _).mp hc

#print axioms divLtMul3527
#print axioms quotCmpExact3527
#print axioms iterativeQuot3527
#print axioms floorWatchThreshold3527
end ATG.PAResearch.ROOT3527
