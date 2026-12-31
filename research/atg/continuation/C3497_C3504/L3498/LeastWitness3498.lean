import ValWidth3498
import OrdinalEnumeration3498
namespace ATG.PAResearch.L3498
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3321 ATG.PAResearch.L3490
open ATG.PAResearch.NativeDynamic2957 ATG.TwoSorted
open Arithmetic (feval beta)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "p2" => powRun A P (twoA A)

-- Actual historical checker syntax, output fixed to one, parameter F
-- constant, candidate x at free slot zero. Not an abstract search oracle.
def valMap3498:TS
 | 0 => .succ .zero
 | 1 => .var 1
 | _ => .var 0
def valD3498:DFormula:=substF valMap3498 rawCheckD
theorem valExact3498(F x:A.α):
 feval E (Arithmetic.push x (fun _=>F)) valD3498↔Check A P rawCheckD (rawEnv A F x):=by
 unfold valD3498 Check
 rw [Arithmetic.substF_eval]
 have he:Arithmetic.envT E (Arithmetic.push x (fun _=>F)) valMap3498=Arithmetic.push (oneA A) (rawEnv A F x):=by
   funext i;rcases i with _|_|i <;> rfl
 rw [he];rfl

def LeastWitness3498(F x:A.α):Prop:=
 Check A P rawCheckD (rawEnv A F x)∧∀y,Check A P rawCheckD (rawEnv A F y)→leP A x y

-- Literal PA least-number principle applied to the actual
-- historical checker, not external well-ordering of model carrier.
include P in
theorem leastWitnessExists3498(F:A.α)(hs:NumericSat A P F):∃x,LeastWitness3498 A P F x:=by
 obtain ⟨y,hy⟩:=hs
 obtain ⟨x,_,hx,hpre⟩:=leastFormula3490 A P valD3498 (fun _=>F) y ((valExact3498 A P F y).mpr hy)
 refine ⟨x,(valExact3498 A P F x).mp hx,?_⟩
 intro j hj
 exact not_lt_le A C _ _ (fun hn=>hpre j hn ((valExact3498 A P F j).mpr hj))

theorem leastWitnessUnique3498(F x y:A.α)(hx:LeastWitness3498 A P F x)(hy:LeastWitness3498 A P F y):x=y:=
 le_antisymm A C _ _ (hx.2 y hy.1) (hy.2 x hx.1)
include P in
theorem leastWitnessIffSat3498(F:A.α):NumericSat A P F↔∃x,LeastWitness3498 A P F x:=
 ⟨leastWitnessExists3498 A P F,fun ⟨x,hx⟩=>⟨x,hx.1⟩⟩

-- Exact least candidate: least width, then least little-endian numeric
-- payload among that width. Also exact unique zero-based ordinal k.
include P in
theorem leastWitnessOrder3498(F x n:A.α)(hF:(M).length F=A.succ n)(h:LeastWitness3498 A P F x):
 ∃width a k,leP A width n∧Candidate3498 A P x width∧ltP A a (p2 width)∧x=A.add (p2 width) a∧
 x=A.succ k∧
 (∀y v,Check A P rawCheckD (rawEnv A F y)→Candidate3498 A P y v→leP A width v)∧
 (∀y b,Check A P rawCheckD (rawEnv A F y)→y=A.add (p2 width) b→leP A a b)∧
 (∀j,ltP A j k→¬Check A P rawCheckD (rawEnv A F (A.succ j))):=by
 obtain ⟨width,hw,hx⟩:=historicalWitnessWidth3498 A P F x n hF h.1
 obtain ⟨a,ha,hEq,_⟩:=payloadExists3498 A P x width hx
 have hpos:=candidatePos3498 A P x width hx
 obtain ⟨k,hk⟩:=(zero_or_succ A C x).resolve_left (((strictPA3085 A P _ _).mpr hpos).2.symm)
 refine ⟨width,a,k,hw,hx,ha,hEq,hk,?_,?_,?_⟩
 · intro y v hy hv
   exact numericWidthMono3498 A P x y width v hx hv (h.2 y hy)
 · intro y b hy hb
   have hle:=h.2 y hy
   rw [hEq,hb] at hle
   exact add_le_cancel_left A C _ _ _ hle
 · intro j hj hh
   have hl:ltP A (A.succ j) x:=by rw [hk];exact (succLt3498 A P j k).mpr hj
   exact lt_not_le A C _ _ hl (h.2 _ hh)

-- Under exact paid stage count s, actual first witness is visited iff
-- its positive numerical marked word is <=s. This holds even for
-- nonstandard stages and witnesses.
include P in
theorem leastWitnessStage3498(F x n last a b s:A.α)(hF:(M).length F=A.succ n)
 (h:LeastWitness3498 A P F x)(he:CandidateEnum3498 A P n last a b):
 (∃j,ltP A j last∧ltP A j s∧Check A P rawCheckD (rawEnv A F (beta E a b j)))↔leP A x s:=by
 constructor
 · rintro ⟨j,hj,hs,hv⟩
   have hbound:leP A (beta E a b j) s:=((stageCoverage3498 A P n last a b s _ he).mp ⟨j,hj,hs,rfl⟩).2
   exact le_trans A C _ _ _ (h.2 _ hv) hbound
 · intro hs
   have hx:=historicalWitnessWidth3498 A P F x n hF h.1
   obtain ⟨j,hj,hjs,hx'⟩:=(stageCoverage3498 A P n last a b s x he).mpr ⟨hx,hs⟩
   exact ⟨j,hj,hjs,hx'.symm ▸ h.1⟩

-- Exact abstract exhaustion: all candidates paid through count last
-- fail iff original NumericSat is false. No unproved machine-run premise.
include P in
theorem enumExhaustion3498(F n last a b s:A.α)(hF:(M).length F=A.succ n)
 (he:CandidateEnum3498 A P n last a b)(hPay:leP A last s):
 (∀j,ltP A j last→ltP A j s→¬Check A P rawCheckD (rawEnv A F (beta E a b j)))↔¬NumericSat A P F:=by
 constructor
 · intro h hSat
   obtain ⟨x,hx⟩:=hSat
   have hd:=historicalWitnessWidth3498 A P F x n hF hx
   obtain ⟨j,hj,hJ,_⟩:=enumComplete3498 A P n last a b x he hd
   exact h j hj (lt_le_trans A C _ _ _ hj hPay) (hJ.symm ▸ hx)
 · intro h j _ _ hVal
   exact h ⟨_,hVal⟩
#print axioms valExact3498
#print axioms leastWitnessExists3498
#print axioms leastWitnessUnique3498
#print axioms leastWitnessIffSat3498
#print axioms leastWitnessOrder3498
#print axioms leastWitnessStage3498
#print axioms enumExhaustion3498
end ATG.PAResearch.L3498
