import GuardedAdviceEnumerate
import GuardedPortfolioLower
import GuardedFamilyLower

/-! Actual finite uniform omission for the advice-enriched guarded
program syntax. Every listed term and every possible bounded numeric
assignment is tested in parallel, with a polynomial number of choices.
The existing unlike-prime lower bound is applied to that actual family. -/
namespace ATG.GuardedAdviceAvoidance
open ATG.GuardedResourcePrograms ATG.GuardedAdviceEncoding ATG.GuardedAdvicePrograms
open ATG.GuardedAdviceEnumerate ATG.GuardedGateCompiler ATG.GuardedRationalScales
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.ResidueCharacterApprox
open ATGPaperIIIModSyntax
open ATG.CoordinateResourcePrograms (getS)
noncomputable section

theorem packSize_linear (r k : Nat) : packSize r k≤(26*k+3)*(r+1) := by
  unfold packSize start adviceWidth T
  ring_nf
  omega

theorem pack_host_fit {B L t q k : Nat} (hB : 1≤B) (hBL : B<L)
    (ht : 26*k+5≤t) (hq : q<t) :
    packSize (2^(t^B)+q) k≤2^(t^L)+2 := by
  let c:=26*k+3
  have ht2 : 2≤t := by omega
  have htB : t≤t^B := by simpa using Nat.pow_le_pow_right (by omega : 0<t) hB
  have hqB : q<2^(t^B) := hq.trans (htB.trans_lt (Nat.lt_pow_self (by decide : 1<2)))
  have hr : 2^(t^B)+q+1≤2^(t^B+1) := by rw [pow_succ];omega
  have hpow := Nat.pow_le_pow_right (by omega : 0<t) (show B+1≤L by omega)
  rw [pow_succ] at hpow
  have hpos : 1≤t^B := Nat.pow_pos (by omega)
  have hL : c+(t^B+1)≤t^L := by dsimp [c]; nlinarith
  have hc : c≤2^c := (Nat.lt_pow_self (by decide : 1<2)).le
  calc
    _ ≤ c*(2^(t^B)+q+1) := packSize_linear _ _
    _ ≤ 2^c*2^(t^B+1) := Nat.mul_le_mul hc hr
    _ = 2^(c+(t^B+1)) := (pow_add 2 c (t^B+1)).symm
    _ ≤ 2^(t^L)+2 := (Nat.pow_le_pow_right (by decide) hL).trans (by omega)

theorem actual_uniform_advice_avoidance (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (C A B L : Nat) (hA : 1≤A) (hAB : A<B) (hBL : B<L) (H : Nat→Nat)
    (hH : ∀ t,1≤t→H (2^(t^L))≤2^(C*t^A))
    {k : Nat} (codes : Fin k→AProgram) :
    ∃ t₀,∀ t≥t₀,∃ X : List Bool,X.length=2^(t^B)+q ∧
      ∀ i : Fin k,∀ a : Nat→Nat,(∀ j,a j≤T (2^(t^B)+q))→
        ¬ModLocal q (2^(t^B)+q) (trim X) (getS (runA p H (2^(t^L)) X a (codes i))) := by
  classical
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  let K := Finset.univ.sup (fun i : Fin k=>support (codes i))
  have hK : ∀ i : Fin k,support (codes i)≤K :=
    fun i=>Finset.le_sup (f:=fun i=>support (codes i)) (Finset.mem_univ i)
  let r := hostTarget B L q
  let F := familyUnion (fun i : Fin k=>
    checkedAdviceFamily p q H r hp (codes i) K (hostTarget_bound B L q))
  obtain ⟨t₀,hN⟩ := impossible_guarded_family p q hpq C A B L hA hAB hBL H hH F
  refine ⟨max (max t₀ (26*K+5)) (q+1),fun t ht=>?_⟩
  have ht0 : t₀≤t := by omega
  have htk : 26*K+5≤t := by omega
  have hqt : q<t := by omega
  have hB : 1≤B := by omega
  have hpack := pack_host_fit hB hBL htk hqt
  have hlen : 2^(t^B)+q≤2^(t^L)+2 := by unfold packSize start at hpack;omega
  have hr : r (2^(t^L))=2^(t^B)+q := hostTarget_at (by omega) hlen
  by_contra! h
  apply hN t ht0
  intro X hx
  -- The underlying finite union is over fixed terms, the inner OR is
  -- over the actual (T+1)^K bounded numeric assignments.
  have hEq (i : Fin k) := ((checkedAdviceFamily p q H r hp (codes i) K
    (hostTarget_bound B L q)).correct (2^(t^L)) X (hx ▸ hlen) ()).symm.trans
      (checkedAdviceFamily_exact p q H r hp hq (codes i) K (hK i)
        (hostTarget_bound B L q) (2^(t^L)) X (hx.trans hr.symm) (hr.symm ▸ hpack))
  simp only [hr]
  simp only [hr] at hEq
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨a,_,hlocal,hbit⟩ := (hEq i).mp hi
    exact (ATG.MixedPortfolioLower.actual_final_bit q (2^(t^B)+q) hq X _ hlocal).mp hbit
  · intro hz
    obtain ⟨i,a,ha,hv⟩ := h X hx
    exact ⟨i,(hEq i).mpr ⟨a,fun j _=>ha j,hv,
      (ATG.MixedPortfolioLower.actual_final_bit q (2^(t^B)+q) hq X _ hv).mpr hz⟩⟩

#print axioms packSize_linear
#print axioms pack_host_fit
#print axioms actual_uniform_advice_avoidance
end
end ATG.GuardedAdviceAvoidance
