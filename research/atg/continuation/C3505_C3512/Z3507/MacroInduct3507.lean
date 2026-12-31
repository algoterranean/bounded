import MacroSyntax3507
import SourceHorizon3491
import WrapperBound3479
namespace ATG.PAResearch.Z3507
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3491 ATG.PAResearch.ROOT3479
open ATG.TwoSorted PaperI.NativeFormula PaperI.TerminalFormula
open Arithmetic(feval teval)
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

def MacroExists3507(q b n T Z Qw Bw Nw Tw W mx call out cost i:A.α):Prop:=
 ∃row s h,MacroPacket3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost i row s h
def macroLoopD3507:DFormula:=.imp (dlt (.var 0) (.var 4)) (.ex (.ex (.ex macroD3507)))
def macroLoopEnv3507(q b n T Z Qw Bw Nw Tw W mx call out cost:A.α):A.Env:=fun j=>match j with
 |0=>q|1=>b|2=>n|3=>T|4=>Z|5=>Qw|6=>Bw|7=>Nw|8=>Tw|9=>W|10=>mx|11=>call|12=>out|_=>cost
include P in
theorem macroLoopExact3507(q b n T Z Qw Bw Nw Tw W mx call out cost i:A.α):
 feval E (Arithmetic.push i (macroLoopEnv3507 A q b n T Z Qw Bw Nw Tw W mx call out cost)) macroLoopD3507↔
 (ltP A i T→MacroExists3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost i):=by
 unfold macroLoopD3507 MacroExists3507
 change (feval E _ (dlt _ _)→∃row s h,feval E (Arithmetic.push h (Arithmetic.push s (Arithmetic.push row (Arithmetic.push i (macroLoopEnv3507 A q b n T Z Qw Bw Nw Tw W mx call out cost))))) macroD3507)↔_
 rw [Arithmetic.dlt_eval E H]
 apply imp_congr_right;intro hi
 apply exists_congr;intro row
 apply exists_congr;intro s
 apply exists_congr;intro h
 exact macroExact3507 A P _

-- Literal PA induction through all internal live source times.
-- Source time T is a genuine first terminal; never postulate a live
-- source boundary at T itself. The successor callback is precisely
-- the remaining physical macro recurrence for one actual source step.
include P in
theorem macroAll3507(q b n T Z Qw Bw Nw Tw W mx call out cost:A.α)
 (hb:MacroExists3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost A.zero)
 (hs:∀i,ltP A (A.succ i) T→
   MacroExists3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost i→
   MacroExists3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost (A.succ i)):
 ∀i,ltP A i T→MacroExists3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost i:=by
 let η:=macroLoopEnv3507 A q b n T Z Qw Bw Nw Tw W mx call out cost
 have hbase:feval E (Arithmetic.push A.zero η) macroLoopD3507:=
   (macroLoopExact3507 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hb)
 have hstep(i:A.α)(h:feval E (Arithmetic.push i η) macroLoopD3507):
   feval E (Arithmetic.push (A.succ i) η) macroLoopD3507:=by
   apply (macroLoopExact3507 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hi
   have hlt:=lt_trans A C _ _ _ (lt_self_succ A C i) hi
   exact hs i hi ((macroLoopExact3507 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h hlt)
 intro i hi
 exact (macroLoopExact3507 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C macroLoopD3507 η hbase hstep i) hi

include P in
theorem macroBudgetStep3507(call cost i row row':A.α)
 (h:leP A row (A.add (A.add call (num M 33)) (A.mul cost i)))
 (hstep:leP A row' (A.add row cost)):
 leP A row' (A.add (A.add call (num M 33)) (A.mul cost (A.succ i))):=by
 apply le_trans A C _ _ _ hstep
 rw [(C).mulS,←add_assoc A C]
 exact addMono3479 A P _ _ _ _ h (le_refl A C _)

-- Genuine firstRecord guarantees T>0 and t=T−1 exists in the
-- model. Use literal induction to reach final live macro boundary;
-- the actual last macro/terminal provider is separate.
include P in
theorem macroLast3507(q b n T src Z U Qw Bw Nw Tw W mx call out cost:A.α)(ans:Bool)
 (hrec:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M src Z U) (firstRecord ans))
 (hb:MacroExists3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost A.zero)
 (hs:∀i,ltP A (A.succ i) T→
   MacroExists3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost i→
   MacroExists3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost (A.succ i)):
 ∃i,T=A.succ i∧MacroExists3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost i:=by
 obtain ⟨i,hi,hlt,_,_,_,_,_⟩:=firstPredecessor3491 A P q b n T src Z U ans hrec
 exact ⟨i,hi,macroAll3507 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hs i hlt⟩

#print axioms macroLoopExact3507
#print axioms macroAll3507
#print axioms macroBudgetStep3507
#print axioms macroLast3507
end ATG.PAResearch.Z3507
