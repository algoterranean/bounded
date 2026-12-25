import PaperIVCoordinateEncoding1087
import PaperIVCharTwoCount1081
import PaperIVPrimeQuery1081
namespace ATG.PaperIVCoordinate1087
open ATG.PaperIVCoordinate1077 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut Polynomial

/-- Malformed input and no-wrap failures have no accepting branches.
The verifier uses one proposed bit per listed weight (no subset search). -/
def verify (d : Nat) (input mask : List Bool) : Bool :=
  match decode input with
  | none => false
  | some q => valid d q && decide (mask.length=q.weights.length ∧
      weightedSum q.weights mask=q.target)

def acceptedCount (d : Nat) (input : List Bool) : Nat :=
  match decode input with
  | none => 0
  | some q => ((masks q.weights.length).filter (verify d input)).length

def modAccept (p d : Nat) (input : List Bool) : Bool :=
  decide (acceptedCount d input % p ≠ 0)

theorem malformed_reject (d : Nat) (input : List Bool)
    (h : decode input=none) (mask : List Bool) :
    verify d input mask=false ∧ acceptedCount d input=0 := by
  simp [verify,acceptedCount,h]

theorem promise_reject (d : Nat) (input : List Bool) (q : Query)
    (h : decode input=some q) (hv : valid d q=false) (mask : List Bool) :
    verify d input mask=false ∧ acceptedCount d input=0 := by
  simp [verify,acceptedCount,h,hv]

theorem verifier_exact (d : Nat) (input : List Bool) (q : Query)
    (h : decode input=some q) (hv : valid d q=true) (mask : List Bool) :
    verify d input mask=true ↔
      mask ∈ masks q.weights.length ∧ weightedSum q.weights mask=q.target := by
  simp [verify,h,hv,mem_masks_iff]

theorem acceptedCount_exact (d : Nat) (input : List Bool) (q : Query)
    (h : decode input=some q) (hv : valid d q=true) :
    acceptedCount d input=subsetCount q.weights q.target := by
  rw [indexed_count_exact,acceptedCount,h]
  change (List.filter (verify d input) _).length = _
  congr 1
  apply List.filter_congr
  intro mask hm
  have hlen := (mem_masks_iff _ _).mp hm
  by_cases he : weightedSum q.weights mask=q.target <;> simp [verify,h,hv,hlen,he]

/-- Canonical representative of the actual polynomial quotient product;
the no-wrap promise is used here and nowhere in decoding the input. -/
noncomputable def queryCoordinate {K : Type*} [CommRing K] (d : Nat) (q : Query) (a : K) : K :=
  (generating (R:=K) q.weights %ₘ (X^(d^q.depth)-C a)).coeff q.target

theorem queryCoordinate_exact {K : Type*} [CommRing K] [Nontrivial K]
    (d : Nat) (q : Query) (a : K) (hv : valid d q=true) :
    queryCoordinate d q a=(subsetCount q.weights q.target : K) := by
  have hh : q.target<d^q.depth ∧ q.weights.sum<d^q.depth := of_decide_eq_true hv
  rw [queryCoordinate,generating_no_wrap _ _ _ hh.2,coefficient_is_count]

theorem actualCoordinate_acceptance {K : Type*} [CommRing K] [Nontrivial K]
    (d : Nat) (input : List Bool) (q : Query) (a : K)
    (h : decode input=some q) (hv : valid d q=true) :
    queryCoordinate d q a=(acceptedCount d input : K) := by
  rw [acceptedCount_exact d input q h hv,queryCoordinate_exact _ _ _ hv]

theorem cnf_accepted_count {n m : Nat} (F : CNF3 n m) (d : Nat) (hd : 2≤d)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    acceptedCount d (cnfBits F)=Fintype.card (SatAssignments (clauseTally F)) := by
  rw [acceptedCount_exact _ _ _ (cnfBits_decode F) (cnfQuery_valid F d hd)]
  change subsetCount (literalWeights F) (digitCode (targetDigits n m))=_
  rw [indexed_count_exact,mask_filter_length_eq_card, Fintype.card_congr ((cnfMaskEquiv F).trans (maskListEquiv F)).symm]

theorem cnf_mod_accept {n m : Nat} (F : CNF3 n m) (p d : Nat) (hd : 2≤d)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    modAccept p d (cnfBits F)=true ↔ Fintype.card (SatAssignments (clauseTally F))%p≠0 := by
  simp [modAccept,cnf_accepted_count F d hd]

theorem query_ZMod_residue (p d : Nat) (input : List Bool) (q : Query) (a : ZMod p)
    (hp : p.Prime) (h : decode input=some q) (hv : valid d q=true) :
    (queryCoordinate d q a).val=acceptedCount d input%p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [actualCoordinate_acceptance _ _ _ _ h hv]
  exact ZMod.val_natCast _ _

theorem query_ZMod_accept (p d : Nat) (input : List Bool) (q : Query) (a : ZMod p)
    (hp : p.Prime) (h : decode input=some q) (hv : valid d q=true) :
    modAccept p d input=true ↔ (queryCoordinate d q a).val≠0 := by
  rw [query_ZMod_residue p d input q a hp h hv]
  simp [modAccept]

#print axioms malformed_reject
#print axioms promise_reject
#print axioms verifier_exact
#print axioms acceptedCount_exact
#print axioms queryCoordinate_exact
#print axioms actualCoordinate_acceptance
#print axioms cnf_accepted_count
#print axioms cnf_mod_accept
#print axioms query_ZMod_residue
#print axioms query_ZMod_accept
end ATG.PaperIVCoordinate1087
