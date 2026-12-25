import PaperIPMMHardFinite
import GuardedSubpowerWholeTheory

/-! One actual countable cap for every separately fixed subpower
guard, with sampling at all integral powers of two rather than only
even exponent squares. The same cap is small at every polynomial host.
No monotonicity of the chosen individual envelopes is assumed. -/
namespace PaperI.HardNative
open ATG.GuardedSubpowerDiagonal
open PaperI.PMM ATG.TwoSorted
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem sample_single_host (f : Nat→Nat) (hf : StandardSubpower f) (e : Nat) :
    SampleSubpower (fun t=>f ((2^t+2)^e)) := by
  by_cases he:e=0
  · subst e
    simpa only [pow_zero] using sample_constant (f 1)
  intro d
  let K:=32*(e+1)
  obtain ⟨a,ha⟩:=hf (d*K)
  refine ⟨max a 8,fun t ht=>?_⟩
  have ht8:8≤t:=(le_max_right _ _).trans ht
  have htA:a≤t:=(le_max_left _ _).trans ht
  let u:=(2^t+2)^e
  have htU:t≤u := by
    have hp : 2^t+2≤u := by
      change _≤(2^t+2)^e
      simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0<2^t+2) (show 1≤e by omega)
    exact (Nat.lt_pow_self (by decide : 1<2)).le.trans ((Nat.le_add_right _ _).trans hp)
  have hu : u≤2^((t+1)*e) := by
    have h2 : 2≤2^t:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤t by omega)
    have hh : 2^t+2≤2^(t+1):=by rw [pow_succ];omega
    exact (Nat.pow_le_pow_left hh e).trans_eq (pow_mul _ _ _).symm
  have hpow:=ha u (htA.trans htU)
  have hK:0<K:=by dsimp [K];omega
  have hExp:(t+1)*e≤(t/4)*K := by
    have h:t+1≤32*(t/4):=by omega
    dsimp [K]
    calc
      _≤(32*(t/4))*e:=Nat.mul_le_mul_right _ h
      _≤(32*(t/4))*(e+1):=Nat.mul_le_mul_left _ (by omega)
      _=(t/4)*(32*(e+1)):=by ring
  by_contra! hf'
  have hbad:=Nat.pow_lt_pow_left hf' hK.ne'
  change (2^(t/4))^K<((f u)^d)^K at hbad
  rw [←pow_mul,←pow_mul] at hbad
  exact (not_lt_of_ge ((hpow.trans hu).trans (Nat.pow_le_pow_right (by decide) hExp))) hbad

def hardGuardSample (j t : Nat) : Nat :=
  let p:=(Encodable.decode (α:=Formula×Nat) j).getD (.truth,0)
  chosenEnvelope p.1 ((2^t+2)^p.2)

theorem hardGuardSample_subpower (j : Nat) : SampleSubpower (hardGuardSample j) := by
  let p:=(Encodable.decode (α:=Formula×Nat) j).getD (.truth,0)
  exact sample_single_host (chosenEnvelope p.1) (chosenEnvelope_subpower p.1) p.2

theorem hardGuardSample_at (g : Formula) (d t : Nat) :
    hardGuardSample (Encodable.encode (g,d)) t=chosenEnvelope g ((2^t+2)^d) := by
  simp [hardGuardSample,Encodable.encodek]

def hardCap (n : Nat) : Nat := diagonalValue hardGuardSample (Nat.log 2 n)

theorem hardCap_at (t : Nat) : hardCap (2^t)=diagonalValue hardGuardSample t := by
  unfold hardCap
  rw [Nat.log_pow (by decide : 1<2)]

theorem hardCap_pos (n : Nat) : 0<hardCap n := prefix_one _ _ _

theorem hardCap_dominates (g : Formula) (d : Nat) :
    ∃ U,∀ t≥U,chosenEnvelope g ((2^t+2)^d)≤hardCap (2^t) := by
  obtain ⟨U,hU⟩:=diagonal_dominates hardGuardSample hardGuardSample_subpower (Encodable.encode (g,d))
  exact ⟨U,fun t ht=>by rw [hardCap_at,←hardGuardSample_at];exact hU t ht⟩

/-- The exact small-at-scale requirement of PMM HardFinite is verified
for every fixed polynomial power-of-two host. -/
theorem hardCap_small_every_host (C : Nat) : SmallAtScale (fun t=>hardCap (2^(C*t))) := by
  intro a e ha
  by_cases hc:C=0
  · subst C
    let z:=(hardCap 1+1)^e
    refine ⟨a*z,fun t ht=>?_⟩
    have hz:z≤t/a:=(Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm] using ht)
    simpa [z] using (Nat.lt_pow_self (a:=2) (n:=z) (by decide : 1<2)).le.trans
      (Nat.pow_le_pow_right (by decide : 0<2) hz)
  let K:=8*a*(C+1)
  have hK:0<K:=by unfold K;positivity
  obtain ⟨U,hU⟩:=diagonal_subpower hardGuardSample hardGuardSample_subpower (e*K)
  refine ⟨max U (2*a*(e+2)),fun t ht=>?_⟩
  have htU:U≤C*t := (le_max_left _ _).trans (ht.trans (by simpa using Nat.mul_le_mul_right t (Nat.pos_of_ne_zero hc)))
  have hte:2*a*(e+2)≤t:=(le_max_right _ _).trans ht
  have hhalf: e≤t/(2*a):=(Nat.le_div_iff_mul_le (by omega : 0<2*a)).mpr (by nlinarith)
  have hlarge:2≤t/(2*a):=(Nat.le_div_iff_mul_le (by omega : 0<2*a)).mpr (by nlinarith : 2*(2*a)≤t)
  have hExp:(C*t)/4≤(t/(2*a))*K := by
    -- A coarser integer bound suffices: t ≤ (t/(2*a))*4*a.
    have hT:t≤(t/(2*a))*(4*a):=by
      have hde:=Nat.mod_add_div t (2*a)
      have hm:=Nat.mod_lt t (by omega : 0<2*a)
      nlinarith
    calc
      _≤C*t:=Nat.div_le_self _ _
      _≤C*((t/(2*a))*(4*a)):=Nat.mul_le_mul_left _ hT
      _≤(t/(2*a))*K:=by dsimp [K];nlinarith
  let v:=hardCap (2^(C*t))
  have hp:v^(e*K)≤2^((C*t)/4):=by unfold v;rw [hardCap_at];exact hU _ htU
  have hv:v^e≤2^(t/(2*a)):=by
    by_contra! hh
    have hbad:=Nat.pow_lt_pow_left hh hK.ne'
    rw [←pow_mul,←pow_mul] at hbad
    exact (not_lt_of_ge (hp.trans (Nat.pow_le_pow_right (by decide) hExp))) hbad
  have hpos:1≤v:=hardCap_pos _
  calc
    (v+1)^e≤(2*v)^e:=Nat.pow_le_pow_left (by omega) _
    _=2^e*v^e:=mul_pow _ _ _
    _≤2^(t/(2*a))*2^(t/(2*a)):=Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hhalf) hv
    _≤2^(t/a):=by
      rw [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le ha).mpr
      have hh:=Nat.div_mul_le_self t (2*a)
      nlinarith

#print axioms sample_single_host
#print axioms hardGuardSample_subpower
#print axioms hardGuardSample_at
#print axioms hardCap_at
#print axioms hardCap_pos
#print axioms hardCap_dominates
#print axioms hardCap_small_every_host
end
end PaperI.HardNative
