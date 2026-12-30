import UniformSchema2853
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2709 ATG.PAResearch.L2701
open Primrec
open Arithmetic (feval push)
set_option maxHeartbeats 1500000

def failureSchema2853(e d:Nat):DFormula:=
  schemaInstance2853 (.neg pureSigma2Matrix2813) e d

-- Actual standard proof-checker relation for the exact ordinary
-- finite-code/degree failure schema (not merely a truth oracle).
def proofFamily2853(p:Nat)(q:Nat×Nat):Prop:=
  numericProofPlus p (gnumDF (failureSchema2853 q.1 q.2))=true

theorem proofFamilyPR2853:PrimrecRel proofFamily2853:=by
  have hc:Primrec (fun q:Nat×Nat=>gnumDF (failureSchema2853 q.1 q.2)):=
    schemaCodePR2853 (.neg pureSigma2Matrix2813)
  exact Primrec.eq.comp (numericProofPlus_PR.comp fst (hc.comp snd)) (const true)

theorem proofFamilyExact2853(e d:Nat):
    (∃p,proofFamily2853 p (e,d))↔Nonempty (HilbertPA (failureSchema2853 e d)):=
  ((normOf_numeric (fun _=>0) _).symm.trans (normOf_standard (fun _=>0) _))

theorem failureSchemaProof2853 (h:¬PNP.Complexity.PeqNP)(e d:Nat):
    Nonempty (HilbertPA (failureSchema2853 e d)):=
  @schemaProof2853 (.neg pureSigma2Matrix2813) (.neg matrixBound2813) sigma2MatrixClosed2813
    ((standard_Pi2_2813 (fun _=>0)).mpr h) e d

-- Exact semantic strength: total proof search for all fixed instances
-- is equivalent to standard P≠NP. Uniformity of PA derivability of
-- the universal closure is a different question.
theorem proofFamilyTotalIff2853:(∀q:Nat×Nat,∃p,proofFamily2853 p q)↔¬PNP.Complexity.PeqNP:=by
  constructor
  · intro h
    apply (standard_Pi2_2813 (fun _=>0)).mp
    intro e d
    obtain ⟨p⟩:=(proofFamilyExact2853 e d).mp (h (e,d))
    apply (schemaTruth2853 (.neg pureSigma2Matrix2813) e d (fun _=>0)).mp
    exact hilbert_sound2805 StandardNat StandardNat_PA (fun _=>(0:Nat)) p
  · intro h q
    exact (proofFamilyExact2853 q.1 q.2).mpr (failureSchemaProof2853 h q.1 q.2)

def leastProofFamily2853(p:Nat)(q:Nat×Nat):Prop:=
  proofFamily2853 p q∧∀j<p,¬proofFamily2853 j q

theorem leastProofFamilyPR2853:PrimrecRel leastProofFamily2853:=by
  have h := proofFamilyPR2853.not.forall_mem_list.comp (list_range.comp fst) snd
  have h' : PrimrecRel (fun (k:Nat)(p:Nat×Nat)=>∀j<k,¬proofFamily2853 j p) :=
    h.of_eq (by intro a;simp)
  exact proofFamilyPR2853.and h'

theorem leastProofFamilyTotal2853 (h:¬PNP.Complexity.PeqNP)(q:Nat×Nat):
    ∃!p,leastProofFamily2853 p q:=by
  classical
  have he:∃p,proofFamily2853 p q:=proofFamilyTotalIff2853.mpr h q
  let p:=Nat.find he
  have hp:leastProofFamily2853 p q:=⟨Nat.find_spec he,fun j hj=>Nat.find_min he hj⟩
  refine ⟨p,hp,?_⟩
  intro j hj
  by_contra hn
  rcases Nat.lt_or_gt_of_ne hn with hl|hl
  · exact hp.2 j hl hj.1
  · exact hj.2 p hl hp.1

#print axioms proofFamilyPR2853
#print axioms proofFamilyExact2853
#print axioms failureSchemaProof2853
#print axioms proofFamilyTotalIff2853
#print axioms leastProofFamilyPR2853
#print axioms leastProofFamilyTotal2853
end ATG.PAResearch.L2781
