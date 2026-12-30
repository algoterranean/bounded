import BoundedPR2829
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2709
open Primrec
open Arithmetic (feval push)
set_option maxHeartbeats 2000000

-- The exact matrix environment uses coordinates [w,z,d,e].
abbrev Quad2829:=Nat×Nat×Nat×Nat
def envQuad2829 (q:Quad2829):Nat→Nat
  | 0=>q.2.2.2
  | 1=>q.2.2.1
  | 2=>q.2.1
  | 3=>q.1
  | _=>0

theorem envQuad_PR2829 (i:Nat):Primrec (fun q:Quad2829=>envQuad2829 q i):=by
  rcases i with _|_|_|_|i
  · exact snd.comp (snd.comp snd)
  · exact fst.comp (snd.comp snd)
  · exact fst.comp snd
  · exact fst
  · exact const 0

theorem envQuad_exact2829 (q:Quad2829):envQuad2829 q=
    push (A:=StandardNat) q.2.2.2 (push q.2.2.1 (push q.2.1 (push q.1 (fun _=>(0:Nat))))):=by
  funext i
  rcases i with _|_|_|_|i <;> rfl

theorem genericMatrixPR2829 {f:DFormula}(hf:Bounded f):PrimrecPred (fun q:Quad2829=>
    ¬feval StandardNat (push q.2.2.2 (push q.2.2.1 (push q.2.1 (push q.1 (fun _=>(0:Nat)))))) f):=by
  have h:=bounded_eval_PR2829 (.neg hf) envQuad2829 envQuad_PR2829
  apply h.of_eq
  intro q
  change (¬f.evalE (envQuad2829 q))↔_
  exact (not_congr (standard_formula_eval f (envQuad2829 q))).symm.trans
    (by rw [envQuad_exact2829])

theorem nativeMatrixPR2829:PrimrecPred (fun q:Quad2829=>
    counterexampleRel2821 StandardNat q.1 q.2.1 q.2.2.1 q.2.2.2):=
  @genericMatrixPR2829 pureSigma2Matrix2813 matrixBound2813

def codedWitness2829 (k:Nat)(p:Nat×Nat):Prop:=
  counterexampleRel2821 StandardNat p.1 p.2 (Nat.unpair k).1 (Nat.unpair k).2

theorem codedWitnessPR2829:PrimrecRel codedWitness2829:=by
  have h:Primrec (fun a:Nat×(Nat×Nat)=>
      ((a.2.1,a.2.2,(Nat.unpair a.1).1,(Nat.unpair a.1).2):Quad2829)):=
    (fst.comp snd).pair ((snd.comp snd).pair (unpair.comp fst))
  exact nativeMatrixPR2829.comp h

def leastCodedWitness2829 (k:Nat)(p:Nat×Nat):Prop:=
  codedWitness2829 k p∧∀j<k,¬codedWitness2829 j p

theorem leastCodedWitnessPR2829:PrimrecRel leastCodedWitness2829:=by
  have h := codedWitnessPR2829.not.forall_mem_list.comp (list_range.comp fst) snd
  have h' : PrimrecRel (fun (k:Nat)(p:Nat×Nat)=>∀j<k,¬codedWitness2829 j p) :=
    h.of_eq (by intro a; simp)
  exact codedWitnessPR2829.and h' 

-- Standard totality of least-code search under the ordinary premise.
theorem codedWitnessExists2829 (h:¬PNP.Complexity.PeqNP)(p:Nat×Nat):
    ∃k,codedWitness2829 k p:=by
  have hn:¬feval StandardNat (fun _=>(0:Nat)) PA_TDec:=
    fun hc=>h ((standard_named_PeqNP (fun _=>0)).mp hc)
  obtain ⟨z,w,hw⟩:=(counterexampleTotalExact2821 StandardNat StandardNat_PA).mpr hn p.1 p.2
  refine ⟨Nat.pair z w,?_⟩
  unfold codedWitness2829
  rw [Nat.unpair_pair]
  exact hw

theorem leastCodedWitnessExists2829 (h:¬PNP.Complexity.PeqNP)(p:Nat×Nat):
    ∃!k,leastCodedWitness2829 k p:=by
  classical
  let k:=Nat.find (codedWitnessExists2829 h p)
  have hk:leastCodedWitness2829 k p:=⟨Nat.find_spec (codedWitnessExists2829 h p),
    fun j hj=>Nat.find_min (codedWitnessExists2829 h p) hj⟩
  refine ⟨k,hk,?_⟩
  intro j hj
  by_contra hn
  rcases Nat.lt_or_gt_of_ne hn with hl|hl
  · exact hk.2 j hl hj.1
  · exact hj.2 k hl hk.1

#print axioms envQuad_PR2829
#print axioms genericMatrixPR2829
#print axioms nativeMatrixPR2829
#print axioms codedWitnessPR2829
#print axioms leastCodedWitnessPR2829
#print axioms codedWitnessExists2829
#print axioms leastCodedWitnessExists2829
end ATG.PAResearch.L2781
