import GuardedDualJointTheorem
import GuardedDivisorSpectra

/-! Rev941 finite modular truth patterns: a single actual dual hull
omits a whole upper band of primes AND every separately fixed positive
prime power, while satisfying the whole lower guarded source. -/
namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIITrace ATG.GuardedRationalScales ATG.GuardedResourcePrograms
open ATG.NonstandardArithmetic ATGPaperIIIModTheory Filter
open ATGPaperIIINativeOnly ATGPaperIIICNClosedGuard ATGPaperIIICNBareNative
noncomputable section

/-- Omission of the same prime witness rules out a supplied witness
for ANY multiple of that prime, at precisely the same environment. -/
theorem actual_omit_closed_multiple (G : DualSeed) (p m a d : Nat)
    (hp : 0<p) (hm : 0<m) (hdiv : p∣m) (r h x : DProgram)
    (hg : ∀ᶠ i in (U : Filter Nat),0<nr G h i ∧ Guard a d (nr G r i) (nr G h i))
    (hfail : ∀ w : DProgram,∀ᶠ i in (U : Filter Nat),
      ¬ATGPaperIIIModSyntax.ModLocal p (nr G r i) (sr G x i) (sr G w i))
    (n : NEnv (hull G)) (s : SEnv (hull G)) :
    ¬Holds (hull G) n s (universalClose (guardedNativeGrant a d m)) := by
  intro H
  have hall : ∀ n' s',Holds (hull G) n' s' (pureNativeH m a d) :=
    fun n' s'=>universalClose_elim _ _ n n' s s' H
  have hc := (closedNativeH_iff_pureNativeH _ (actual_satisfies_V0 G) m a d hm).mpr hall
  have hv := hc (targetEnv G r h) (fun _=>namedStr G x trivial) (target_guard_holds G a d r h x hg)
  have hw := (nativeOnly_iff _ (actual_satisfies_V0 G) m hm _ _).mp hv
  exact actual_target_no_MOD G p hp r h x hfail
    (mod_project_at _ (actual_satisfies_V0 G) m p hm hp hdiv _ _ hw)

/-- Strengthened form of twoPrime_joint_model. The common parameter
thresholds u,v are REAL numbers, and the same model rejects EVERY
proper literal larger guarded prime-power probe of either prime.
No compactness over separately chosen countermodels is used. -/
theorem twoPrime_joint_upper_band (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {s t b u v : ℝ} (hs : 0≤s) (ht : 0≤t)
    (hbs : b≤s) (hbt : b≤t) (hsu : s<u) (htv : t<v) (hu : u≤1) (hv : v≤1) :
    ∃ M : Model.{0,0}, Satisfies M (closedTwoPrime p q s t b) ∧ Nonempty M.Str ∧
      (∀ k a d : Nat,0<a→0<d→a<d→u≤rate a d→∀ n ss,
        ¬Holds M n ss (universalClose (guardedNativeGrant a d (p^(k+1))))) ∧
      (∀ k a d : Nat,0<a→0<d→a<d→v≤rate a d→∀ n ss,
        ¬Holds M n ss (universalClose (guardedNativeGrant a d (q^(k+1))))) := by
  obtain ⟨L,A,B,C,E,hL,hA,hAB,hBL,hC,hCE,hEL,hsA,hBu,htC,hEv⟩ :=
    dual_slack_exponents hs ht hsu htv hu hv
  let P:=rationalDual p q L A B C E
  have hp : 0<p := (Fact.out : p.Prime).pos
  have hq : 0<q := (Fact.out : q.Prime).pos
  have hf := rationalDual_finite p q L A B C E hpq hA hAB hBL hC hCE hEL
  obtain ⟨G,hG,hh,havoid⟩:=dual_common_seed P (commonHost L) hf
  obtain ⟨hP,hQ,hB⟩:=rationalDual_caps p q L A B C E hL hsA htC hbs hbt
  have hpG : G.P.p=p := by rw [hG];rfl
  have hqG : G.P.q=q := by rw [hG];rfl
  have hP' (a d : Nat) (ha : 0<a) (hd : 0<d) (had : a<d) (hr : rate a d<s) :
      CapAdequate G G.P.capP a d := by
    apply numerical_cap_to_actual
    rw [hG,hh]
    exact hP a d ha hd had hr
  have hQ' (a d : Nat) (ha : 0<a) (hd : 0<d) (had : a<d) (hr : rate a d<t) :
      CapAdequate G G.P.capQ a d := by
    apply numerical_cap_to_actual
    rw [hG,hh]
    exact hQ a d ha hd had hr
  have hB' (a d : Nat) (ha : 0<a) (hd : 0<d) (had : a<d) (hr : rate a d<b) :
      CapAdequate G G.P.capNative a d := by
    apply numerical_cap_to_actual
    rw [hG,hh]
    exact hB a d ha hd had hr
  refine ⟨hull G,?_,⟨defaultStr G⟩,?_,?_⟩
  · rw [←hpG,←hqG]
    exact closedSeed_satisfies _ _ (actual_twoPrimeCut G s t b (hpG ▸ hp) (hqG ▸ hq) hP' hQ' hB')
  · intro k a d ha hd had hr n ss
    have hgpu := common_group_guard (m:=p) (B:=B) (L:=L) (b:=a) (e:=d)
      (by omega) hBL (by simpa [Nat.mul_comm] using (rate_lt_iff hL hd).mp (hBu.trans_le hr))
    have hgp : ∀ᶠ i in (U : Filter Nat),0<nr G .base i ∧ Guard a d (nr G .leftSize i) (nr G .base i) := by
      apply hgpu.mono
      intro i hi
      change 0<G.host i+2 ∧ Guard a d (min (G.P.leftN (G.host i)) (G.host i+2)) (G.host i+2)
      rw [hG,hh]
      exact ⟨by omega,hi⟩
    exact actual_omit_closed_multiple G p (p^(k+1)) a d hp (Nat.pow_pos hp)
      (by rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _) .leftSize .base .leftInput hgp
      (fun w=>(havoid w).mono fun i hi=>hi.1) n ss
  · intro k a d ha hd had hr n ss
    have hgqu := common_group_guard (m:=q) (B:=E) (L:=L) (b:=a) (e:=d)
      (by omega) hEL (by simpa [Nat.mul_comm] using (rate_lt_iff hL hd).mp (hEv.trans_le hr))
    have hgq : ∀ᶠ i in (U : Filter Nat),0<nr G .base i ∧ Guard a d (nr G .rightSize i) (nr G .base i) := by
      apply hgqu.mono
      intro i hi
      change 0<G.host i+2 ∧ Guard a d (min (G.P.rightN (G.host i)) (G.host i+2)) (G.host i+2)
      rw [hG,hh]
      exact ⟨by omega,hi⟩
    exact actual_omit_closed_multiple G q (q^(k+1)) a d hq (Nat.pow_pos hq)
      (by rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _) .rightSize .base .rightInput hgq
      (fun w=>(havoid w).mono fun i hi=>hi.2) n ss

#print axioms actual_omit_closed_multiple
#print axioms twoPrime_joint_upper_band
end
end ATG.GuardedDualPrograms
