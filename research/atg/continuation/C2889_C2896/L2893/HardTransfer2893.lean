import GuardProofFamily2877
import CompactGeneric2885
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Primrec
set_option maxHeartbeats 1000000

-- A genuine PA-total graph for composing the selected native instance
-- bound with an extractor budget monotone in its witness/proof input.
def transportBound2893(u g r:Nat→Nat)(n:Nat):Nat:=r (Nat.pair n (g (u n)))
theorem transportBoundTotal2893 {u g r:Nat→Nat}
    (U:StandardGraph u)(G:StandardGraph g)(R:StandardGraph r)
    (hU:ModelTotal U)(hG:ModelTotal G)(hR:ModelTotal R):
    ∃H:StandardGraph (transportBound2893 u g r),ModelTotal H:=by
  obtain ⟨I,hI⟩:=actual_PR_total_graph (fun n:Nat=>n) (Primrec.nat_iff.mp Primrec.id)
  let H:=compGraph R (pairGraph I (compGraph G U))
  exact ⟨H,compGraph_total hR (pairGraph_total hI (compGraph_total hG hU))⟩

-- Hardness is quantified over genuine Σ1 functional graphs with
-- every-model PA totality, not a single compiler or named fragment.
def NoPAMajorant2893 (v:Nat→Nat):Prop:=
  ∀(g:Nat→Nat)(G:StandardGraph g),ModelTotal G→∃n,g n<v n

theorem actualWitnessTransferBarrier2893 {u g r v:Nat→Nat}
    (U:StandardGraph u)(G:StandardGraph g)(R:StandardGraph r)
    (hU:ModelTotal U)(hG:ModelTotal G)(hR:ModelTotal R)
    (hard:NoPAMajorant2893 v)
    (base:∀e d:Nat,∃k≤g (Nat.pair e d),codedWitness2829 k (e,d))
    (mono:∀n a b:Nat, a ≤ b → r (Nat.pair n a)≤r (Nat.pair n b)):
    ¬(∀n k:Nat,codedWitness2829 k (u n).unpair→v n≤r (Nat.pair n k)):=by
  intro tr
  obtain ⟨H,hH⟩:=transportBoundTotal2893 U G R hU hG hR
  obtain ⟨n,hn⟩:=hard _ H hH
  obtain ⟨k,hk,hW⟩:=base (u n).unpair.1 (u n).unpair.2
  rw [Nat.pair_unpair] at hk
  have hv:=Nat.le_trans (tr n k hW) (mono n _ _ hk)
  exact (Nat.not_lt_of_ge hv) hn

-- An external target proof predicate may be e.g. the Freund PH
-- instances in a fixed IΣ_j or uniform IΣ_{n-2}. Its proof bound
-- hardness premise is supplied externally from his theorem.
def NoPAProofBound2893(Target:Nat→Nat→Prop):Prop:=
  ∀(g:Nat→Nat)(G:StandardGraph g),ModelTotal G→∃n,∀p≤g n,¬Target p n

theorem actualProofTransferBarrier2893 {u g r:Nat→Nat}(Target:Nat→Nat→Prop)
    (U:StandardGraph u)(G:StandardGraph g)(R:StandardGraph r)
    (hU:ModelTotal U)(hG:ModelTotal G)(hR:ModelTotal R)
    (hard:NoPAProofBound2893 Target)
    (base:∀e d:Nat,∃p≤g (Nat.pair e d),proofFamily2853 p (e,d))
    (mono:∀n a b:Nat, a ≤ b → r (Nat.pair n a)≤r (Nat.pair n b)):
    ¬(∀n p:Nat,proofFamily2853 p (u n).unpair→∃q≤r (Nat.pair n p),Target q n):=by
  intro tr
  obtain ⟨H,hH⟩:=transportBoundTotal2893 U G R hU hG hR
  obtain ⟨n,hn⟩:=hard _ H hH
  obtain ⟨p,hp,hP⟩:=base (u n).unpair.1 (u n).unpair.2
  rw [Nat.pair_unpair] at hp
  obtain ⟨q,hq,hT⟩:=tr n p hP
  exact hn q (Nat.le_trans hq (mono n _ _ hp)) hT

#print axioms transportBoundTotal2893
#print axioms actualWitnessTransferBarrier2893
#print axioms actualProofTransferBarrier2893
end ATG.PAResearch.L2781
