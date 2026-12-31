import ActualIndex3535
import RawCap3321
namespace ATG.PAResearch.ROOT3543
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3277 ATG.PAResearch.L3293 ATG.PAResearch.L3321 ATG.PAResearch.L3338 ATG.PAResearch.L3261
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3519 ATG.PAResearch.Z3427 ATG.PAResearch.D3428 ATG.PAResearch.D3420 ATG.PAResearch.A3521 ATG.PAResearch.ROOT3527 ATG.PAResearch.Z3531 ATG.PAResearch.ROOT3535
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P

-- Crucial distinction: a stage sentinel may legitimately accept a YES
-- occurring after the original raw time cap, within the last admitted
-- stage. It is sufficient to preserve timely YES, terminate with either
-- sign, and project any acceptance to an actual (possibly later) O YES.
def StageCapCompile3543(O:A.α):Prop:=
 ∀h,leP A (oneA A) h→∃e d,leP A (oneA A) d∧NumericValid A P e∧
   ∀F,F≠A.zero→
   (NumericTerminal A P true O F h→NumericTerminal A P true e F d)∧
   (NumericTerminal A P true e F d∨NumericTerminal A P false e F d)∧
   (NumericTerminal A P true e F d→∃cap,RawTerminal3321 A P true O F cap)

-- Any actual eventual terminal in a real history can be assigned a
-- literal internal clock degree. It need not be the original cap.
include P in
theorem eventualTerminal3543(e F cap:A.α)(v:Bool)
 (h:RawTerminal3321 A P v e F cap)(hF:F≠A.zero):
 ∃d,NumericTerminal A P v e F d:=by
 obtain ⟨n,hn⟩:=nonzeroLength3277 A P F hF
 let B:=A.add n (twoA A)
 have hb:leP A (twoA A) B:=add_ge_right A C _ _
 have hh:leP A (A.succ cap) (pw B cap):=
   powerGraphLower2933 A P B cap _ hb ((powRun_graph A P _ _ _).mpr rfl)
 have hc:leP A cap (pw B cap):=le_trans A C _ _ _
   (lt_le A _ _ (lt_self_succ A C _)) hh
 exact ⟨cap,(rawOrdinaryClock3321 A P e F n cap (pw B cap) v hn
   ((powRun_graph A P _ _ _).mpr rfl)).mp (rawCapMono3321 A P e F cap _ v h hc)⟩

include P in
theorem timelyRaw3543(e F d:A.α)(v:Bool)(h:NumericTerminal A P v e F d)(hF:F≠A.zero):
 ∃cap,RawTerminal3321 A P v e F cap:=by
 obtain ⟨n,hn⟩:=nonzeroLength3277 A P F hF
 exact ⟨pw (A.add n (twoA A)) d,(rawOrdinaryClock3321 A P e F n d
   (pw (A.add n (twoA A)) d) v hn ((powRun_graph A P _ _ _).mpr rfl)).mpr h⟩

-- The old exact cap interface is sufficient but unnecessarily strong.
include P in
theorem exactCapToStageCap3543(O:A.α)(h:CapCompile3321 A P O):
 StageCapCompile3543 A P O:=by
 intro H hH
 obtain ⟨e,d,hd,hvalid,hcap⟩:=h H hH
 refine ⟨e,d,hd,hvalid,?_⟩
 intro F hF
 obtain ⟨hy,hn⟩:=hcap F hF
 refine ⟨hy,?_,?_⟩
 · by_cases hc:NumericTerminal A P true O F H
   · exact Or.inl (hy hc)
   · exact Or.inr (hn hc)
 · intro he
   by_contra hno
   have hc:¬NumericTerminal A P true O F H:=fun hh=>hno (timelyRaw3543 A P _ _ _ true hh hF)
   exact Bool.noConfusion (verdictUnique3277 A P e F d d true false he (hn hc))

-- Sound total stage-cap simulation of a positive-fast O implies
-- ordinary SAT decision, irrespective of late O acceptance.
include P in
theorem stageCapPositiveToOrdinary3543(O:A.α)(ρ:A.Env)(hSound:Sound3293 A P O)
 (hCompile:StageCapCompile3543 A P O)(hPos:PositiveFast3321 A P O):feval A ρ PA_TDec:=by
 obtain ⟨h,hh,hpos⟩:=hPos
 obtain ⟨e,d,hd,hvalid,hcap⟩:=hCompile h hh
 apply (actual_named_PA_nonzero A P ρ).mpr
 refine ⟨e,d,hd,(numeric_valid_exact A P e).mp hvalid,?_⟩
 intro F hF
 obtain ⟨hYes,hTotal,hSoundProj⟩:=hcap F hF
 by_cases hs:NumericSat A P F
 · exact Or.inl ⟨(numeric_terminal_exact A P _ _ _ _).mp (hYes (hpos F hF hs)),(numeric_sat_exact A P _).mp hs⟩
 · have hn:NumericTerminal A P false e F d:=by
     rcases hTotal with he|hn
     · obtain ⟨cap,hr⟩:=hSoundProj he
       obtain ⟨D,ht⟩:=eventualTerminal3543 A P _ _ _ true hr hF
       exact False.elim (hSound D F hF (Or.inl ⟨ht,hs⟩))
     · exact hn
   exact Or.inr ⟨(numeric_terminal_exact A P _ _ _ _).mp hn,fun h=>hs ((numeric_sat_exact A P _).mpr h)⟩

include P in
theorem actualExpandedStageEquiv3543(O c:A.α)(ρ:A.Env)
 (release:WitnessRelease3338 A P O c (ActualExpandedReceipt3535 A P))
 (sound:Sound3293 A P O)(cap:StageCapCompile3543 A P O):
 feval A ρ PA_TDec↔PositiveFast3321 A P O:=
 ⟨fun hd=>actualExpandedPositive3535 A P O c ρ hd release,
   stageCapPositiveToOrdinary3543 A P O ρ sound cap⟩

#print axioms eventualTerminal3543
#print axioms timelyRaw3543
#print axioms exactCapToStageCap3543
#print axioms stageCapPositiveToOrdinary3543
#print axioms actualExpandedStageEquiv3543
end ATG.PAResearch.ROOT3543
