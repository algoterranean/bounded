import FlipBackData3475
import OutputPrefixInduct3463
namespace ATG.PAResearch.Z3475
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.PAResearch.Z3467
open Arithmetic (feval teval)
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- Literal arbitrary internal reverse sweep from data-position L
-- towards the left marker. Free [i,L,q,b,n,T,start,mx,k,U,r,out,W].
-- Under the existential remaining h, the literal row/head are start+i
-- and mx+1+h, with i+h=L.
def flipBackMap3475:TS:=fun j=>match j with
 | 0 => .var 3
 | 1 => .var 4
 | 2 => .var 5
 | 3 => .var 6
 | 4 => .add (.var 7) (.var 1)
 | 5 => coeffT3356 27
 | 6 => .succ (.var 5)
 | 7 => .add (.succ (.var 8)) (.var 0)
 | 8 => .var 8
 | 9 => .var 9
 | 10 => .var 10
 | 11 => .var 11
 | 12 => .var 12
 | _ => .var 13
def flipBackRunD3475:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF flipBackMap3475 reboundD3475)))
def flipBackEnv3475(L q b n T start mx k U r out W:A.α):A.Env:=fun j=>match j with
 |0=>L|1=>q|2=>b|3=>n|4=>T|5=>start|6=>mx|7=>k|8=>U|9=>r|10=>out|_=>W
def FlipBackCore3475(i L q b n T start mx k U r out W:A.α):Prop:=
 ∃h,A.add i h=L∧ReboundFrame A P q b n T (A.add start i) (num M 27) (A.succ n)
    (A.add (A.succ mx) h) mx k U r out W

include P in
theorem flipBackRunExact3475(i L q b n T start mx k U r out W:A.α)(hr:leP A r mx):
 feval E (Arithmetic.push i (flipBackEnv3475 A L q b n T start mx k U r out W)) flipBackRunD3475↔
    (leP A i L→FlipBackCore3475 A P i L q b n T start mx k U r out W):=by
 unfold flipBackRunD3475 FlipBackCore3475
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h (Arithmetic.push i (flipBackEnv3475 A L q b n T start mx k U r out W))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,reboundDExact3475 A P]
 · simp only [flipBackMap3475,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P]
   rfl
 · exact hr

include P in
theorem flipBackAll3475(ρ:A.Env)(q b n T start e W F mx k U r L out:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start L) T)
    (hr:leP A r mx)(hL:leP A L k)(ho:leP A out T)
    (hBase:ReboundFrame A P q b n T start (num M 27) (A.succ n)
      (A.add (A.succ mx) L) mx k U r out W):
    ∀i,leP A i L→FlipBackCore3475 A P i L q b n T start mx k U r out W:=by
  let η:=flipBackEnv3475 A L q b n T start mx k U r out W
  have hb:feval E (Arithmetic.push A.zero η) flipBackRunD3475:=
    (flipBackRunExact3475 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hr).mpr
      (fun _=>⟨L,zero_add A C _,by rw [(C).add0];exact hBase⟩)
  have hs(i:A.α)(hp:feval E (Arithmetic.push i η) flipBackRunD3475):
      feval E (Arithmetic.push (A.succ i) η) flipBackRunD3475:=by
    apply (flipBackRunExact3475 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hr).mpr;intro hi
    have hlt:ltP A i L:=(succ_le_lt A C _ _).mp hi
    have ht:ltP A (A.add start i) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hlt) hEnd
    obtain ⟨old,hold,hf⟩:=(flipBackRunExact3475 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hr).mp hp (lt_le A _ _ hlt)
    obtain ⟨p,hp⟩:=hlt
    have he:old=A.succ p:=add_cancel_left A C _ _ i (hold.trans hp.symm)
    subst old
    have hpL:ltP A p L:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (by rw [←hold];exact add_ge_right A C _ _)
    have hpk:ltP A p k:=lt_le_trans A C _ _ _ hpL hL
    rw [(C).addS,←succ_add A C,←queryBase3431] at hf
    have hh:=flipBackData3475 A P ρ q b n T (A.add start i) e W F mx k U r out p ctx ht ho hr hpk hf
    rw [←(C).addS] at hh
    refine ⟨p,?_,hh⟩;rw [succ_add A C,←(C).addS];exact hold
  intro i hi
  exact (flipBackRunExact3475 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hr).mp (expanded_induction A C flipBackRunD3475 η hb hs i) hi

-- Complete actual post-write state27 sweep and final 1 emission.
-- Preserves the entire old physical output across the whole interval,
-- and exact new positive query data (already made at state26 write).
include P in
theorem flipBackExit3475(ρ:A.Env)(q b n T start e W F mx k U r L out:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.succ (A.add start L)) T)
    (hr:leP A r mx)(hL:leP A L k)(ho:leP A out T)
    (hBase:ReboundFrame A P q b n T start (num M 27) (A.succ n)
      (A.add (A.succ mx) L) mx k U r out W):
    ReboundFrame A P q b n T (A.succ (A.add start L)) (num M 13) (A.succ n) (A.succ mx)
      mx k U r (A.succ out) W∧leP A (A.succ out) T∧
      (M).bit (sOutBit M q b n T (A.succ (A.add start L)) out) W∧
      ∀j,ltP A j out→((M).bit (sOutBit M q b n T start j) W↔(M).bit (sOutBit M q b n T (A.succ (A.add start L)) j) W):=by
  have ht:ltP A (A.add start L) T:=(succ_le_lt A C _ _).mp hEnd
  obtain ⟨old,hold,hf⟩:=flipBackAll3475 A P ρ q b n T start e W F mx k U r L out ctx (lt_le A _ _ ht) hr hL ho hBase L (le_refl A C _)
  have he:old=A.zero:=add_cancel_left A C _ _ L (hold.trans ((C).add0 _).symm)
  subst old;rw [(C).add0] at hf
  obtain ⟨hnext,hout,hbit,_⟩:=flipBackEmit3467 A P ρ q b n T (A.add start L) e W F mx k U r out ctx ht hr ho hf
  have hEnd':leP A (A.add start (A.succ L)) T:=by rw [(C).addS];exact hEnd
  obtain ⟨_,_,_,_,hkeep⟩:=outputPrefixEnd3463 A P q b n T start out W (A.succ L) e F ctx.hBody hEnd' ho hBase.2
  refine ⟨hnext,hout,hbit,?_⟩
  simpa only [(C).addS] using hkeep

#print axioms flipBackRunExact3475
#print axioms flipBackAll3475
#print axioms flipBackExit3475
end ATG.PAResearch.Z3475
