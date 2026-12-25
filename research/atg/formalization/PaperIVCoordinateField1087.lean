import PaperIVCoordinateVerifier1087
namespace ATG.PaperIVCoordinate1087
open ATG.PaperIVCoordinate1077 ATG.PaperIVPrimeConstruct1081 ATG.PaperIVFieldCoordinate1080
open Polynomial

noncomputable def actualFieldCoordinate {K : Type*} [Field K]
    (d : Nat) (q : Query) (a : K) (hd : 1≤d) : K :=
  let g : K[X] := X^(d^q.depth)-C a
  let hg : g.Monic := monic_X_pow_sub_C _ (by
    have hd' : 0<d := by omega
    positivity)
  ((AdjoinRoot.modByMonicHom hg)
    (AdjoinRoot.mk g (generating (R:=K) q.weights))).coeff q.target

theorem actualFieldCoordinate_eq {K : Type*} [Field K]
    (d : Nat) (q : Query) (a : K) (hd : 1≤d) :
    actualFieldCoordinate d q a hd=queryCoordinate d q a := by
  dsimp only [actualFieldCoordinate,queryCoordinate]
  rw [AdjoinRoot.modByMonicHom_mk]

theorem odd_actual_query (p : Nat) (hp : p.Prime) (hp2 : p≠2)
    (xs : List Bool) (q : Query) (hq : decode xs=some q) (hv : valid 2 q=true) :
    ∃ b : ZMod p, ∃ x : Pair p, ∃ hb : Irreducible (X^2-C b : (ZMod p)[X]),
      letI : Fact p.Prime := ⟨hp⟩
      letI : Fact (Irreducible (X^2-C b : (ZMod p)[X])) := ⟨hb⟩
      chooseParams p=some (b,x) ∧
      Irreducible (powerBinomial (pairEval b x) q.depth) ∧
      (baseCoordinate b (actualFieldCoordinate 2 q (pairEval b x) (by decide))).val =
        acceptedCount 2 xs%p := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,x,h,hb,hg⟩ := chooseParams_correct p hp hp2
  letI : Fact (Irreducible (X^2-C b : (ZMod p)[X])) := ⟨hb⟩
  refine ⟨b,x,hb,h,hg _,?_⟩
  rw [actualFieldCoordinate_eq,actualCoordinate_acceptance _ _ _ _ hq hv,
      baseCoordinate_natCast]
  exact ZMod.val_natCast _ _

open ATG.PaperIVCharTwoField1081
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Irreducible quad) := ⟨quad_irreducible⟩

theorem parity_actual_query (xs : List Bool) (q : Query)
    (hq : decode xs=some q) (hv : valid 3 q=true) :
    Irreducible (X^(3^q.depth)-C a4) ∧
    (parityBase (actualFieldCoordinate 3 q a4 (by decide))).val=acceptedCount 3 xs%2 := by
  refine ⟨F4_binomial _,?_⟩
  rw [actualFieldCoordinate_eq,actualCoordinate_acceptance _ _ _ _ hq hv,
      parityBase_natCast]
  exact ZMod.val_natCast _ _

#print axioms actualFieldCoordinate_eq
#print axioms odd_actual_query
#print axioms parity_actual_query
end ATG.PaperIVCoordinate1087
