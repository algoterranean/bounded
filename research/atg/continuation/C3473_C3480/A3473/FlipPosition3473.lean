import ReverseAll3473
import FlipSweep3473
namespace ATG.PAResearch.A3473
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.A3377 ATG.PAResearch.Z3459 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def tokenTime3473(start c:A.α):A.α:=A.add (s3 A (s3 A start)) (A.mul (num M 3) c)
noncomputable def revSeekTime3473(start c:A.α):A.α:=s3 A (s3 A (tokenTime3473 A P start c))
include P in
theorem tripleLe3473(i:A.α):leP A i (s3 A i):=by rw [s3Add3473 A P];exact add_ge_left A _ _
include P in
theorem reverseUnitFromClose3473(ρ:A.Env)(q b n T start e W F mx K U r B out v:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (revSeekTime3473 A P start (A.succ v)) T)
 (ho:leP A out T)(hu:UnitWord3459 A P v A.zero B)
 (hf:ClearFrame A P q b n T start (num M 43) (A.succ n) (pos3473 A P mx K (A.succ v) 11) mx K U r (unitLength3459 A P v) B out W):
 ClearFrame A P q b n T (revSeekTime3473 A P start (A.succ v)) (num M 26) (A.succ n) (pos3473 A P mx K A.zero 5) mx K U r (unitLength3459 A P v) B out W:=by
 let c:=A.succ v
 let a:=unitLength3459 A P v
 let st:=tokenTime3473 A P start c
 have hp1:leP A (s3 A st) T:=le_trans A C _ _ _ (tripleLe3473 A P _) hEnd
 have hp2:leP A st T:=le_trans A C _ _ _ (tripleLe3473 A P _) hp1
 have hp3:leP A (s3 A (s3 A start)) T:=le_trans A C _ _ _ (add_ge_left A _ _) hp2
 have hp4:leP A (s3 A start) T:=le_trans A C _ _ _ (tripleLe3473 A P _) hp3
 have close2:=readClose3473 A P mx K U r B v 2 (by decide) hu
 have close1:=readClose3473 A P mx K U r B v 1 (by decide) hu
 have close0:=readClose3473 A P mx K U r B v 0 (by decide) hu
 simp at close2 close1 close0
 rw [pos3_3473 A P mx K c 8] at close2 hf
 rw [posSucc3473 A P mx K c 9,posSucc3473 A P mx K c 8] at close1
 rw [posSucc3473 A P mx K c 8] at close0
 have f50:=revClose3473 A P ρ q b n T start e W F mx K U r a B out _ ctx hp4 ho close2 close1 close0 hf
 have term2:=readTerm3473 A P mx K U r B v 2 (by decide) hu
 have term1:=readTerm3473 A P mx K U r B v 1 (by decide) hu
 have term0:=readTerm3473 A P mx K U r B v 0 (by decide) hu
 simp at term2 term1 term0
 rw [pos3_3473 A P mx K c 5] at term2 f50
 rw [posSucc3473 A P mx K c 6,posSucc3473 A P mx K c 5] at term1
 rw [posSucc3473 A P mx K c 5] at term0
 have f57:=revTerm3473 A P ρ q b n T (s3 A start) e W F mx K U r a B out _ ctx hp3 ho term2 term1 term0 f50
 have fSign:=reverseStrokeExit3473 A P ρ q b n T (s3 A (s3 A start)) e W F mx K U r B out v ctx hp2 ho hu f57
 have sign2:=readOpen3473 A P mx K U r B v 5 (by decide) hu
 have sign1:=readOpen3473 A P mx K U r B v 4 (by decide) hu
 have sign0:=readOpen3473 A P mx K U r B v 3 (by decide) hu
 simp at sign2 sign1 sign0
 rw [pos3_3473 A P mx K A.zero 2] at sign2 fSign
 rw [posSucc3473 A P mx K A.zero 3,posSucc3473 A P mx K A.zero 2] at sign1
 rw [posSucc3473 A P mx K A.zero 2] at sign0
 have f66:=revSign3473 A P ρ q b n T st e W F mx K U r a B out _ ctx hp1 ho sign2 sign1 sign0 fSign
 have seek0:=readOpen3473 A P mx K U r B v 2 (by decide) hu
 have seek1:=readOpen3473 A P mx K U r B v 3 (by decide) hu
 have seek2:=readOpen3473 A P mx K U r B v 4 (by decide) hu
 simp at seek0 seek1 seek2
 rw [posSucc3473 A P mx K A.zero 2] at seek1
 rw [posSucc3473 A P mx K A.zero 3,posSucc3473 A P mx K A.zero 2] at seek2
 have f26:=flipSeek3473 A P ρ q b n T (s3 A st) e W F mx K U r a B out _ ctx hEnd ho seek0 seek1 seek2 f66
 rw [←pos3_3473 A P mx K A.zero 2] at f26
 exact f26

noncomputable def flipPositionTime3473(start K v:A.α):A.α:=
 revSeekTime3473 A P (flipSweepTime3473 A start K (off3473 A P (A.succ v) 11)) (A.succ v)

include P in
theorem actualFlipPosition3473(ρ:A.Env)(q b n T start e W F mx K U r B out v:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (flipPositionTime3473 A P start K v) T)
 (ho:leP A out T)(hr:leP A r mx)(hu:UnitWord3459 A P v A.zero B)
 (hf:ClearFrame A P q b n T start (num M 24) (A.succ n) (A.succ mx) mx K U r (unitLength3459 A P v) B out W):
 ClearFrame A P q b n T (flipPositionTime3473 A P start K v) (num M 26) (A.succ n)
 (A.add (queryBase3431 A mx) (A.add K (num M 5))) mx K U r (unitLength3459 A P v) B out W:=by
 let c:=A.succ v
 let ap:=off3473 A P c 11
 let ts:=flipSweepTime3473 A start K ap
 have ha:A.succ ap=unitLength3459 A P v:=by rw [←offSucc3473 A P c 11,unitLengthStrokes3459 A P];rfl
 have hp:leP A ts T:=by
   have h1:leP A (s3 A (tokenTime3473 A P ts c)) T:=le_trans A C _ _ _ (tripleLe3473 A P _) hEnd
   have h2:leP A (tokenTime3473 A P ts c) T:=le_trans A C _ _ _ (tripleLe3473 A P _) h1
   have h3:leP A (s3 A (s3 A ts)) T:=le_trans A C _ _ _ (add_ge_left A _ _) h2
   exact le_trans A C _ _ _ (tripleLe3473 A P _) (le_trans A C _ _ _ (tripleLe3473 A P _) h3)
 rw [←ha] at hf
 have f43:=flipSweep3473 A P ρ q b n T start e W F mx K U r ap B out ctx hp ho hr hf
 rw [ha,←add_assoc A C] at f43
 have f26:=reverseUnitFromClose3473 A P ρ q b n T ts e W F mx K U r B out v ctx hEnd ho hu f43
 unfold pos3473 off3473 at f26
 rw [(C).mul0,zero_add A C,appendBase3447,add_assoc A C] at f26
 exact f26

#print axioms reverseUnitFromClose3473
#print axioms actualFlipPosition3473
end ATG.PAResearch.A3473
