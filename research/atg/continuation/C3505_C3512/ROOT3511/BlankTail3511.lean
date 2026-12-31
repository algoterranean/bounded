import SourceTrack3503
import PrefixInduct3253
import Initial3029
import StepUnique3269
import TimeoutExact3269
namespace ATG.PAResearch.ROOT3511
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3503
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def blankTail3511(q b n T i W:A.α):Prop:=
 ∀j x,ltP A j (num M 5)→leP A x T→ltP A i x→pairAtI M W (cellAtI M q b n T i j x) A.zero

-- Literal bounded formula, all internal coordinates, not induction on external Nat.
def tailFormula3511:Formula:=
 (all (numeral 5) fun j=>imp (lt j (numeral 5))
   (all dynT fun x=>imp (lt (free 4) x)
      (twoBitValue (dynCell .decision (free 4) j x) zero 1))) 0
def tailD3511:DFormula:=
 substF (fun j=>if j=0 then .var 1 else if j=1 then .var 0 else .var j)
   (trueChecker3157 tailFormula3511 prefixNMap3253 prefixSMap3253)

include P in
theorem tailFormulaExact3511(q b n T e W F i:A.α):
 Eval M (stepEnvI M q b n T i A.zero) (stringsI M e W F) tailFormula3511↔
 blankTail3511 A P q b n T i W:=by
 change (∀j,leP A j (num M 5)→ltI M j (num M 5)→∀x,leP A x T→ltI M i x→
    pairAtI M W (cellAtI M q b n T i j x) A.zero)↔_
 constructor
 · intro h j x hj hx hi
   exact h j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj) x hx ((strictPA3085 A P _ _).mpr hi)
 · intro h j _ hj x hx hi
   exact h j x ((strictPA3085 A P _ _).mp hj) hx ((strictPA3085 A P _ _).mp hi)

include P in
theorem tailDExact3511(q b n T e W F i:A.α):
 feval E (Arithmetic.push i (Arithmetic.push W (fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then e else F))) tailD3511↔
 blankTail3511 A P q b n T i W:=by
 unfold tailD3511
 rw [Arithmetic.substF_eval]
 have he:Arithmetic.envT E (Arithmetic.push i (Arithmetic.push W (fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then e else F)))
    (fun j=>if j=0 then .var 1 else if j=1 then .var 0 else .var j)=Arithmetic.push W (prefixEnv3253 A i q b n T e F):=by
   funext j;rcases j with _|_|_|_|_|_|_|j<;>rfl
 rw [he,trueCheckerExact3157 A P]
 have hn:Arithmetic.envT E (Arithmetic.push W (prefixEnv3253 A i q b n T e F)) prefixNMap3253=
      stepEnvI M q b n T i A.zero:=by funext j;rcases j with _|_|_|_|_|j<;>rfl
 have hs:Arithmetic.envT E (Arithmetic.push W (prefixEnv3253 A i q b n T e F)) prefixSMap3253=
      stringsI M e W F:=by funext j;rcases j with _|_|j<;>rfl
 change Eval M (Arithmetic.envT E (Arithmetic.push W (prefixEnv3253 A i q b n T e F)) prefixNMap3253) (Arithmetic.envT E (Arithmetic.push W (prefixEnv3253 A i q b n T e F)) prefixSMap3253) tailFormula3511↔_
 rw [hn,hs]
 exact tailFormulaExact3511 A P q b n T e W F i

include P in
theorem tailStart3511(q b n T e W F:A.α)
 (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .decision 0)):
 blankTail3511 A P q b n T A.zero W:=by
 have h:initialI3029 M q b n T W:=(initialExact3029 M q b n T e W F).mp h
 intro j x hj hx _
 exact (h.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).2 x hx

include P in
theorem tailStep3511(q b n T i W rid e:A.α)
 (hprev:blankTail3511 A P q b n T i W)
 (hcur:shapeI2997 M q b n T i W)(hnext:shapeI2997 M q b n T (A.succ i) W)
 (hw:workI M q b n T i rid e W):
 blankTail3511 A P q b n T (A.succ i) W:=by
 intro j x hj hx hix
 have hix':ltP A i x:=lt_trans A C _ _ _ (lt_self_succ A C _) hix
 have hp:=hprev j x hj hx hix'
 obtain ⟨old',ho,hoBit,new',_,_,wr',_,_,mv',_,_,_,hupd⟩:=hw j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
 obtain ⟨⟨p,hpi,_,hp'⟩,_⟩:=hcur.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
 have he':old'=p:=(hp' old' ho).mp hoBit
 have hn':x≠old':=by
   intro he;rw [he,he'] at hix'
   exact lt_irrefl A C i (lt_le_trans A C _ _ _ hix' hpi)
 have hres:=sourceCellUpdate3503 A P q b n T i j old' wr' W x A.zero hupd hx hp
 rw [if_neg hn',scEq3005 A P] at hres
 exact hres

#print axioms tailFormulaExact3511
#print axioms tailDExact3511
#print axioms tailStart3511
#print axioms tailStep3511
end ATG.PAResearch.ROOT3511
