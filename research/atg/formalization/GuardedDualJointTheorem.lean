import GuardedDualScaleParameters
import GuardedDualFiniteSeed

namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIITrace ATG.GuardedRationalScales ATG.GuardedResourcePrograms
open ATG.NonstandardArithmetic ATGPaperIIIModTheory Filter
noncomputable section

theorem rationalDual_finite (p q L A B C E : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (hA : 1≤A) (hAB : A<B) (hBL : B<L)
    (hC : 1≤C) (hCE : C<E) (hEL : E<L) :
    FiniteJointAvoidance (rationalDual p q L A B C E) (commonHost L) := by
  let P:=rationalDual p q L A B C E
  have hL : 0<L := by omega
  have hp : 2≤p := (Fact.out : p.Prime).two_le
  have hq : 2≤q := (Fact.out : q.Prime).two_le
  letI : Fact P.p.Prime := ‹Fact p.Prime›
  letI : Fact P.q.Prime := ‹Fact q.Prime›
  apply eventual_joint_avoidance_succ P hpq 1 A B 1 C E L hA hC hAB hCE (by omega) (by omega)
    (fun t ht=>by rw [(rationalDual_small p q L A B C E _).1,hostCap_at hL,one_mul])
    (fun t ht=>by rw [(rationalDual_small p q L A B C E _).2,hostCap_at hL,one_mul])
    (fun i=>2^((i+1)^B)+p) (fun i=>2^((i+1)^E)+q)
  apply (eventually_above (max (p+3) (q+3))).mono
  intro i hi
  let t:=i+1
  have ht : max (p+3) (q+3)≤t := by dsimp [t];omega
  have hb : 1≤B := by omega
  have he : 1≤E := by omega
  have h1:=groupLength_bound (m:=p) hb hBL ((le_max_left ..).trans ht)
  have h2:=groupLength_bound (m:=q) he hEL ((le_max_right ..).trans ht)
  have hn1 : 2^(t^B)+p ≤ (p-1)*(2^(t^B)+p) := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2^(t^B)+p) (show 1≤p-1 by omega)
  have hn2 : 2^(t^E)+q ≤ (q-1)*(2^(t^E)+q) := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2^(t^E)+q) (show 1≤q-1 by omega)
  change 2^(t^B)+p≤2^(t^B)+p ∧ 2^(t^E)+q≤2^(t^E)+q ∧
    2^(t^B)+p≤2^(t^L)+2 ∧ 2^(t^E)+q≤2^(t^L)+2 ∧
    (2^(t^B)+p)*(p-1)=groupLength p B L (2^(t^L)) ∧
    (2^(t^E)+q)*(q-1)=groupLength q E L (2^(t^L)) ∧
    P.leftN (2^(t^L))+P.rightN (2^(t^L))≤2^(t^L)+2
  refine ⟨le_rfl,le_rfl,by omega,by omega,?_,?_,rationalDual_total_blocks p q L A B C E t hb hBL he hEL ht⟩
  · rw [groupLength_at hL,Nat.mul_comm]
  · rw [groupLength_at hL,Nat.mul_comm]

/-- One actual two-sorted model of the entire mixed weak source theory
    omits both larger modular grants simultaneously. The only numerical
    assumptions are strict positive rational target separation, proper
    target rates, and a general baseline no greater than the two cuts.
    Crucially there is no assumed finite avoidance hypothesis. -/
theorem twoPrime_joint_model (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {s t b : ℝ} (hs : 0≤s) (ht : 0≤t) (hbs : b≤s) (hbt : b≤t)
    (a d c e : Nat) (ha : 0<a) (hd : 0<d) (had : a<d)
    (hc : 0<c) (he : 0<e) (hce : c<e)
    (hsa : s<rate a d) (htc : t<rate c e) :
    ∃ M : Model.{0,0}, Satisfies M (closedTwoPrime p q s t b) ∧ Nonempty M.Str ∧
      (∀ n ss,¬Holds M n ss (universalClose (guardedNativeGrant a d p))) ∧
      (∀ n ss,¬Holds M n ss (universalClose (guardedNativeGrant c e q))) := by
  obtain ⟨L,A,B,C,E,hL,hA,hAB,hBL,hC,hCE,hEL,hsA,hBa,htC,hEc⟩ :=
    dual_slack_exponents hs ht hsa htc (rate_proper hd had).le (rate_proper he hce).le
  let P:=rationalDual p q L A B C E
  have hp : 0<p := (Fact.out : p.Prime).pos
  have hq : 0<q := (Fact.out : q.Prime).pos
  have hf := rationalDual_finite p q L A B C E hpq hA hAB hBL hC hCE hEL
  obtain ⟨G,hG,hh,havoid⟩:=dual_common_seed P (commonHost L) hf
  obtain ⟨hP,hQ,hB⟩:=rationalDual_caps p q L A B C E hL hsA htC hbs hbt
  have hpG : G.P.p=p := by rw [hG];rfl
  have hqG : G.P.q=q := by rw [hG];rfl
  have hP' (u v : Nat) (hu : 0<u) (hv : 0<v) (huv : u<v) (hr : rate u v<s) :
      CapAdequate G G.P.capP u v := by
    apply numerical_cap_to_actual
    rw [hG,hh]
    exact hP u v hu hv huv hr
  have hQ' (u v : Nat) (hu : 0<u) (hv : 0<v) (huv : u<v) (hr : rate u v<t) :
      CapAdequate G G.P.capQ u v := by
    apply numerical_cap_to_actual
    rw [hG,hh]
    exact hQ u v hu hv huv hr
  have hB' (u v : Nat) (hu : 0<u) (hv : 0<v) (huv : u<v) (hr : rate u v<b) :
      CapAdequate G G.P.capNative u v := by
    apply numerical_cap_to_actual
    rw [hG,hh]
    exact hB u v hu hv huv hr
  have hgpu := common_group_guard (m:=p) (B:=B) (L:=L) (b:=a) (e:=d)
    (by omega) hBL (by simpa [Nat.mul_comm] using (rate_lt_iff hL hd).mp hBa)
  have hgqu := common_group_guard (m:=q) (B:=E) (L:=L) (b:=c) (e:=e)
    (by omega) hEL (by simpa [Nat.mul_comm] using (rate_lt_iff hL he).mp hEc)
  have hgp : ∀ᶠ i in (U : Filter Nat),0<nr G .base i ∧ Guard a d (nr G .leftSize i) (nr G .base i) := by
    apply hgpu.mono
    intro i hi
    change 0<G.host i+2 ∧ Guard a d (min (G.P.leftN (G.host i)) (G.host i+2)) (G.host i+2)
    rw [hG,hh]
    exact ⟨by omega,hi⟩
  have hgq : ∀ᶠ i in (U : Filter Nat),0<nr G .base i ∧ Guard c e (nr G .rightSize i) (nr G .base i) := by
    apply hgqu.mono
    intro i hi
    change 0<G.host i+2 ∧ Guard c e (min (G.P.rightN (G.host i)) (G.host i+2)) (G.host i+2)
    rw [hG,hh]
    exact ⟨by omega,hi⟩
  refine ⟨hull G,?_,⟨defaultStr G⟩,?_,?_⟩
  · rw [←hpG,←hqG]
    exact closedSeed_satisfies _ _ (actual_twoPrimeCut G s t b (by simpa [hpG] using hp) (by simpa [hqG] using hq) hP' hQ' hB')
  · intro n ss
    exact actual_omit_closed_grant G p a d hp .leftSize .base .leftInput hgp
      (fun w=>(havoid w).mono fun i hi=>hi.1) n ss
  · intro n ss
    exact actual_omit_closed_grant G q c e hq .rightSize .base .rightInput hgq
      (fun w=>(havoid w).mono fun i hi=>hi.2) n ss

#print axioms rationalDual_finite
#print axioms twoPrime_joint_model
end
end ATG.GuardedDualPrograms
