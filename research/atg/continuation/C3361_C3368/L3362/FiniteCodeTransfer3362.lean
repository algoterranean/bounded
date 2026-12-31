import FiniteRankTransfer3362
import FiniteRank3346
import FullRestore3354
namespace ATG.PAResearch.L3362
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3346 ATG.PAResearch.L3354
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def stdCodeRow3362(q b r:Nat):Nat:=q+1+r*(b+22)
def stdAction3362(q b r j:Nat):Nat:=stdCodeRow3362 q b r+b+2*j
def stdDest3362(raw:List Bool)(q b r:Nat):List Bool:=
  List.ofFn fun j:Fin b=>raw.getD (stdCodeRow3362 q b r+j.val) false

include P in
theorem codeRowNum3362(q b r:Nat):
    codeRowI M (num M q) (num M b) (num M r)=num M (stdCodeRow3362 q b r):=by
  unfold codeRowI sc stdCodeRow3362
  change A.add (A.add (num M q) (oneA A)) (A.mul (num M r) (A.add (num M b) (num M 22)))=_
  rw [←numAdd2973 A P b 22,←numMul2981 A P r (b+22)]
  rw [add_one A C,←numSucc2973 A P q,←numAdd2973 A P]

include P in
theorem actionNum3362(q b r j:Nat):
    actionAtI M (num M q) (num M b) (num M r) (num M j)=num M (stdAction3362 q b r j):=by
  unfold actionAtI stdAction3362
  rw [codeRowNum3362 A P q b r]
  change A.add (num M (stdCodeRow3362 q b r)) (A.add (num M b) (A.mul (num M 2) (num M j)))=_
  rw [←numMul2981 A P 2 j,←numAdd2973 A P,←numAdd2973 A P]
  rw [Nat.add_assoc]

theorem stdDestGet3362(raw:List Bool)(q b r j:Nat)(hj:j<b):
    (stdDest3362 raw q b r).getD j false=raw.getD (stdCodeRow3362 q b r+j) false:=by
  simp [stdDest3362,List.getD_eq_getElem?_getD,hj]

-- Destination match in the actual arbitrary-model rank witness follows
-- from mere standard numerical value of the embedded code's B bits.
include P in
theorem embeddedDest3362(raw:List Bool)(W:A.α)(q b r z:Nat)(hz:z≤q+1)
    (hRank:RankLocal3229 A P (num M q) (num M b) W)
    (hDest:beValue (stdDest3362 raw q b r)=z):
    destRel3229 A P (num M q) (num M b) (embedWord2973 A raw) W (num M r) (num M z):=by
  have he:stdDest3362 raw q b r=standardRankRow3362 A P W b z:=by
    apply beValue_injective
    · simp [stdDest3362,standardRankLen3362 A P]
    · rw [hDest,standardRankValue3362 A P W q b z hz hRank]
  refine ⟨?_,?_⟩
  · rw [←numSucc2973 A P];exact numMono2965 A P _ _ hz
  · intro j hj
    obtain ⟨k,hk,heq⟩:=finiteIndex2973 A P j b (lt_le A _ _ hj)
    have hkb:k<b:=Nat.lt_of_le_of_ne hk (fun h=>((strictPA3085 A P _ _).mpr hj).2 (heq.trans (congrArg (num M) h)))
    subst j
    rw [codeRowNum3362 A P q b r,←numAdd2973 A P,embedWordBit2973 A P]
    rw [←stdDestGet3362 raw q b r k hkb,he]
    exact standardRankGet3362 A P W b z k hkb

def StdPair3362(raw:List Bool)(a v:Nat):Prop:=
  (v=0∧raw.getD a false=false∧raw.getD (a+1) false=false)∨
  (v=1∧raw.getD a false=false∧raw.getD (a+1) false=true)∨
  (v=2∧raw.getD a false=true∧raw.getD (a+1) false=false)
include P in
theorem embeddedPair3362(raw:List Bool)(a v:Nat)(h:StdPair3362 raw a v):
    pairAtI M (embedWord2973 A raw) (num M a) (num M v):=by
  unfold pairAtI
  rw [embedWordBit2973 A P,scEq3005 A P,←numSucc2973 A P,embedWordBit2973 A P]
  rcases h with ⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩
  · exact Or.inl ⟨rfl,Bool.eq_false_iff.mp h0,Bool.eq_false_iff.mp h1⟩
  · exact Or.inr (Or.inl ⟨zero_add A C _,Bool.eq_false_iff.mp h0,h1⟩)
  · exact Or.inr (Or.inr ⟨rfl,h0,Bool.eq_false_iff.mp h1⟩)

#print axioms codeRowNum3362
#print axioms actionNum3362
#print axioms embeddedDest3362
#print axioms embeddedPair3362
end ATG.PAResearch.L3362
