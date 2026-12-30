import CompactGeneric2885
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open ATG.PAResearch.L2669
open Arithmetic (feval teval push)
set_option maxHeartbeats 2000000

-- Generic form hides the very large historical native bounded matrix
-- during proof-weight elaboration.
def compactInstance2893(f:DFormula)(bs:List Bool):DFormula:=instAny f (bitsTerm2885 bs)
theorem compactTruth2893(f:DFormula)(bs:List Bool)(ρ:Nat→Nat):
    feval StandardNat ρ (compactInstance2893 f bs)↔feval StandardNat (push (bitsValue2885 bs) ρ) f:=by
  rw [compactInstance2893,instAny_eval,bitsTermValue2885]

theorem genericTransfer2893(hc:HilbertComplete2805)(f target:DFormula)
    (h:∀(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env),feval A ρ (.all f)↔feval A ρ target)
    (p:Nonempty (HilbertPA target)):
    ∃C:Nat,∀bs:List Bool,∃q:HilbertPA (compactInstance2893 f bs),
      hilbertWeight2885 q≤C*(bs.length+1):=by
  obtain ⟨p⟩:=p
  obtain ⟨q⟩:=hc (.all f) (fun A P ρ=>(h A P ρ).mpr (hilbert_sound2805 A P ρ p))
  obtain ⟨C,hC⟩:=genericLinear2885 f q
  exact ⟨C,fun bs=>⟨compactProof2885 f q bs,hC bs⟩⟩

theorem genericObstruction2893(hc:HilbertComplete2805)(f target:DFormula)
    (h:∀(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env),feval A ρ (.all f)↔feval A ρ target)
    (lb:∀C:Nat,∃bs:List Bool,∀q:HilbertPA (compactInstance2893 f bs),
      C*(bs.length+1)<hilbertWeight2885 q):¬Nonempty (HilbertPA target):=by
  intro p
  obtain ⟨C,hC⟩:=genericTransfer2893 hc f target h p
  obtain ⟨bs,hbs⟩:=lb C
  obtain ⟨q,hq⟩:=hC bs
  exact (Nat.not_lt_of_ge hq) (hbs q)

def nativeFailure2893(bs:List Bool):DFormula:=compactInstance2893 (pairSchema2853 pureSigma2Matrix2813) bs
theorem nativeFailureExact2893(bs:List Bool)(ρ:Nat→Nat):
    feval StandardNat ρ (nativeFailure2893 bs)↔
      ∃z w,¬feval StandardNat (matrixEnv2829 StandardNat
        (bitsValue2885 bs).unpair.1 (bitsValue2885 bs).unpair.2 z w) pureSigma2Matrix2813:=by
  rw [nativeFailure2893,compactTruth2893,pairSchemaModel2853]
  constructor
  · rintro ⟨e,d,z,w,hp,h⟩
    rw [standardPairExact2829] at hp
    rw [hp,Nat.unpair_pair]
    exact ⟨z,w,h⟩
  · rintro ⟨z,w,h⟩
    refine ⟨(bitsValue2885 bs).unpair.1,(bitsValue2885 bs).unpair.2,z,w,?_,h⟩
    rw [standardPairExact2829,Nat.pair_unpair]

theorem pairedNegativeExact2893(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ (.all (pairSchema2853 pureSigma2Matrix2813))↔feval A ρ (.neg PA_TDec):=
  (pairSchemaTotal2853 A P ρ).trans (not_congr (originalEnv2837 A P (fun _=>A.zero) ρ))

#print axioms compactTruth2893
#print axioms genericTransfer2893
#print axioms genericObstruction2893
#print axioms nativeFailureExact2893
#print axioms pairedNegativeExact2893
end ATG.PAResearch.L2781
