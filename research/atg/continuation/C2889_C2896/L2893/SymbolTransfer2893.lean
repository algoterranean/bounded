import CompactGeneric2885
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2709
open ATG.PAResearch.L2669
set_option maxHeartbeats 1000000
-- Hard truth instances with unbounded superpolynomial proof weight
-- in the actual target scale; for finite consistency, scale is log n.
def ProofHardScale2893 (target:Nat→DFormula)(scale:Nat→Nat):Prop:=
  ∀C k:Nat,∃n:Nat,∀q:HilbertPA (target n),
    C*(scale n+1)^k<hilbertWeight2885 q

theorem genericSymbolTransfer2893 (f:DFormula)(target:Nat→DFormula)(scale:Nat→Nat)
    (select:Nat→List Bool)(A k:Nat)
    (sel:∀n,(select n).length≤A*(scale n+1))
    (hard:ProofHardScale2893 target scale)
    (tr:∀n,(p:HilbertPA (instAny f (bitsTerm2885 (select n))))→
      ∃q:HilbertPA (target n),hilbertWeight2885 q≤(hilbertWeight2885 p+scale n+1)^k):
    ¬Nonempty (HilbertPA (.all f)):=by
  rintro ⟨p⟩
  obtain ⟨C,hC⟩:=genericLinear2885 f p
  let D:=C*(A+1)+1
  obtain ⟨n,hn⟩:=hard (D^k) k
  let q:=compactProof2885 f p (select n)
  obtain ⟨z,hz⟩:=tr n q
  have hq:=hC (select n)
  have hlen:(select n).length+1≤(A+1)*(scale n+1):=by
    rw [Nat.add_mul,Nat.one_mul]
    have hh:=sel n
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
  exact (Nat.not_lt_of_ge (Nat.le_trans hz hp)) (hn z)

#print axioms genericSymbolTransfer2893
end ATG.PAResearch.L2781
