import CompactSyntax2885
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open ATG.PAResearch.L2669
open Arithmetic (feval teval push)
set_option maxHeartbeats 2000000
-- Exact proof-tree symbol weight: each conclusion counted once at
-- each actual Hilbert proof constructor, including all earlier subproofs.
def hilbertWeight2885 {f:DFormula}(p:HilbertPA f):Nat :=
  match p with
  | .mp p q => formulaSize2885 f + hilbertWeight2885 p + hilbertWeight2885 q
  | .all_intro q=>formulaSize2885 f+hilbertWeight2885 q
  | _=>formulaSize2885 f

def compactProof2885(f:DFormula)(p:HilbertPA (.all f))(bs:List Bool):
    HilbertPA (instAny f (bitsTerm2885 bs)):=
  .mp (.all_elim f (bitsTerm2885 bs)) p

theorem compactProofSize2885(f:DFormula)(p:HilbertPA (.all f))(bs:List Bool):
    hilbertWeight2885 (compactProof2885 f p bs)≤
      hilbertWeight2885 p+formulaSize2885 f+2+2*formulaSize2885 f*(5*bs.length+1):=by
  have h:=compactInstanceSize2885 f bs
  simp only [compactProof2885,hilbertWeight2885,formulaSize2885]
  rw [Nat.mul_assoc 2 _ _]
  omega

theorem genericLinear2885(f:DFormula)(q:HilbertPA (.all f)):
    ∃C:Nat,∀bs:List Bool,hilbertWeight2885 (compactProof2885 f q bs)≤C*(bs.length+1):=by
  let C:=hilbertWeight2885 q+11*formulaSize2885 f+2
  refine ⟨C,fun bs=>?_⟩
  apply Nat.le_trans (compactProofSize2885 f q bs)
  unfold C
  ring_nf
  omega

#print axioms compactProofSize2885
#print axioms genericLinear2885
end ATG.PAResearch.L2781
