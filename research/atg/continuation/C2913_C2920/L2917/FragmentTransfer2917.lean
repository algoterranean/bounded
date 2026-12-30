import SupportCompact2917
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2709 ATG.PAResearch.L2669 ATG.PAResearch.L2645
set_option maxHeartbeats 1000000

-- Output support can expand with the fixed source support, but the
-- known lower bound must hold in exactly that output fragment.
-- measure is an arbitrary specified output proof size (e.g. finite
-- alphabet text length), NOT necessarily the input proof-node weight.
def FragmentHard2917 (target:List DFormula→Nat→DFormula)
    (out:List DFormula→List DFormula)(scale:Nat→Nat)
    (measure:∀S n,HilbertPA (target S n)→Nat):Prop:=
  ∀(S:List DFormula)(C k:Nat),∃n:Nat,
    ∀q:HilbertPA (target S n),supported2917 q (out S)→
      C*(scale n+1)^k<measure S n q

theorem supportAwareTransfer2917 (f:DFormula)
    (target:List DFormula→Nat→DFormula)(out:List DFormula→List DFormula)(scale:Nat→Nat)
    (measure:∀S n,HilbertPA (target S n)→Nat)
    (hard:FragmentHard2917 target out scale measure)
    (tr:∀S:List DFormula,∃(select:Nat→List Bool)(A k:Nat),
      (∀n,(select n).length≤A*(scale n+1))∧
      (∀n,(p:HilbertPA (compactInstance2893 f (select n)))→supported2917 p S→
        ∃q:HilbertPA (target S n),supported2917 q (out S)∧
          measure S n q≤(hilbertWeight2885 p+scale n+1)^k)):
    ¬Nonempty (HilbertPA (.all f)):=by
  rintro ⟨p⟩
  let S:=inductionSupport2917 p
  obtain ⟨select,A,k,hsel,htr⟩:=tr S
  obtain ⟨C,hC⟩:=genericLinear2885 f p
  let D:=C*(A+1)+1
  obtain ⟨n,hn⟩:=hard S (D^k) k
  let q:=compactProof2885 f p (select n)
  have hqS:supported2917 q S:=by
    intro a ha
    have h:=supportSpecialize2917 f p (select n)
    change a∈inductionSupport2917 (compactProof2885 f p (select n)) at ha
    rw [h] at ha
    exact ha
  obtain ⟨z,hzS,hz⟩:=htr n q hqS
  have hq:=hC (select n)
  have hlen:(select n).length+1≤(A+1)*(scale n+1):=by
    rw [Nat.add_mul,Nat.one_mul]
    have hh:=hsel n
    omega
  have hq':hilbertWeight2885 q≤C*((A+1)*(scale n+1)):=
    Nat.le_trans hq (Nat.mul_le_mul_left C hlen)
  have hh:hilbertWeight2885 q+scale n+1≤D*(scale n+1):=by
    unfold D
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  have hp:(hilbertWeight2885 q+scale n+1)^k≤D^k*(scale n+1)^k:=by
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left hh _
  exact (Nat.not_lt_of_ge (Nat.le_trans hz hp)) (hn z hzS)

#print axioms supportAwareTransfer2917
end ATG.PAResearch.L2781
