import PaperIIIActualKPatterns
import PaperIIIActualFinitePrimeCut

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open ATGPaperIIIInterpreterStageOrder ATGPaperIIICNBareNative ATGPaperIIIModNative PaperI.Native
noncomputable section

/-- Probe with full index one included. The separately fixed power label
    is used only on the prime axis; B carries no hidden machine choice. -/
structure WideProbe where
  k:Nat
  a:Nat
  d:Nat
  pos:0<a
  le:a≤d

def WideProbe.rate (z:WideProbe) : ℝ := ATG.GuardedResourcePrograms.rate z.a z.d
def WideProbe.Hsentence (p:Nat) (z:WideProbe) : FullFormula :=
  universalClose (guardedNativeGrant z.a z.d (p^(z.k+1)))
def WideProbe.Bsentence (z:WideProbe) : FullFormula := universalClose (BGrant z.a z.d)

theorem WideProbe.den_pos (z:WideProbe) : 0<z.d := z.pos.trans_le z.le
theorem WideProbe.rate_pos (z:WideProbe) : 0<z.rate :=
  ATG.GuardedResourcePrograms.rate_pos z.pos z.den_pos
theorem WideProbe.rate_le_one (z:WideProbe) : z.rate≤1 := by
  rcases lt_or_eq_of_le z.le with h|h
  · exact (rate_proper z.den_pos h).le
  · have hd:(z.d:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt z.den_pos)
    simp [WideProbe.rate,ATG.GuardedResourcePrograms.rate,h,hd]

theorem WideProbe.rate_eq_one (z:WideProbe) (h:z.a=z.d) : z.rate=1 := by
  have hd:(z.d:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt z.den_pos)
  simp [WideProbe.rate,ATG.GuardedResourcePrograms.rate,h,hd]

theorem wide_H_down (M:Model) (HV:Satisfies M V0.Axiom) (p:Nat) (hp:0<p)
    (x y:WideProbe) (h:x.rate≤y.rate) (n:NEnv M) (ss:SEnv M)
    (H:Holds M n ss (y.Hsentence p)) : Holds M n ss (x.Hsentence p) := by
  have hy:∀ n' ss',Holds M n' ss' (pureNativeH (p^(y.k+1)) y.a y.d) := by
    intro n' ss'
    exact universalClose_elim M _ n n' ss ss' H
  have hbase:∀ n' ss',Holds M n' ss' (pureNativeH p y.a y.d) :=
    (pureNative_power M HV p y.k y.a y.d hp).mp hy
  have hcross:x.a*y.d≤y.a*x.d:=(rate_le_iff x.den_pos y.den_pos).mp h
  have hx:=pureNative_order M HV p x.a x.d y.a y.d hp x.den_pos hcross hbase
  exact close_from_all M _ ((pureNative_power M HV p x.k x.a x.d hp).mpr hx) n ss

theorem wide_B_down (M:Model) (HV:Satisfies M V0.Axiom) (x y:WideProbe)
    (h:x.rate≤y.rate) (n:NEnv M) (ss:SEnv M)
    (H:Holds M n ss y.Bsentence) : Holds M n ss x.Bsentence := by
  have HB:∀ n' ss',Holds M n' ss' (BGrant y.a y.d):=by
    intro n' ss'
    exact universalClose_elim M _ n n' ss ss' H
  have hc:x.a*y.d≤y.a*x.d:=(rate_le_iff x.den_pos y.den_pos).mp h
  exact close_from_all M _ (B_grant_order M HV x.a x.d y.a y.d x.den_pos hc HB) n ss

theorem wide_B_to_H (M:Model) (HV:Satisfies M V0.Axiom) (p:Nat) (hp:0<p)
    (x y:WideProbe) (h:y.rate≤x.rate) (n:NEnv M) (ss:SEnv M)
    (H:Holds M n ss x.Bsentence) : Holds M n ss (y.Hsentence p) := by
  have HB:∀ n' ss',Holds M n' ss' (BGrant x.a x.d) := by
    intro n' ss'
    exact universalClose_elim M _ n n' ss ss' H
  have hc:y.a*x.d≤x.a*y.d:=(rate_le_iff y.den_pos x.den_pos).mp h
  have HB':∀ n' ss',Holds M n' ss' (BGrant y.a y.d) :=
    B_grant_order M HV y.a y.d x.a x.d y.den_pos hc HB
  have HF:=B_native_fixed_grant M HV y.a y.d y.pos HB'
    (markedCode p) (modCode p) (modCode_valid p hp)
  have HG:∀ n' ss',Holds M n' ss' (pureNativeH p y.a y.d):=
    actual_fixed_to_guarded M HV p y.a y.d hp y.pos HF
  exact close_from_all M _ ((pureNative_power M HV p y.k y.a y.d hp).mpr HG) n ss

/-- Any strict lower band u<1 which omits all proper probes at or
    above it also omits every wide probe above u, including one. -/
theorem wide_H_omit (M:Model) (HV:Satisfies M V0.Axiom) (p:Nat) (hp:0<p)
    (u:ℝ) (hu0:0≤u) (hu1:u<1)
    (H:∀ k a d:Nat,0<a→0<d→a<d→u≤rate a d→∀ n ss,
      ¬Holds M n ss (universalClose (guardedNativeGrant a d (p^(k+1)))))
    (y:WideProbe) (hy:u≤y.rate) (n:NEnv M) (ss:SEnv M) :
    ¬Holds M n ss (y.Hsentence p) := by
  rcases lt_or_eq_of_le y.le with h|h
  · exact H y.k y.a y.d y.pos y.den_pos h hy n ss
  · intro Htrue
    obtain ⟨a,d,ha,hd,had,hua,ha1⟩:=exists_rate_between hu0 hu1 le_rfl
    let x:WideProbe:=⟨y.k,a,d,ha,had.le⟩
    have hx:x.rate≤y.rate:=by
      change rate a d≤y.rate
      rw [y.rate_eq_one h]
      exact ha1.le
    exact H y.k a d ha hd had hua.le n ss (wide_H_down M HV p hp x y hx n ss Htrue)

/-- Choose a genuine proper omission band even if the smallest
    negative probe is index one, by taking a midpoint below it. -/
theorem choose_wide_band (s:ℝ) (A B:Finset WideProbe) (hs:0≤s) (hs1:s<1)
    (hA:∀ x∈A,x.rate<1) (hB:∀ y∈B,s<y.rate)
    (hAB:∀ x∈A,∀ y∈B,x.rate<y.rate) :
    ∃ l u:ℝ,s≤l ∧ 0≤l ∧ l<u ∧ u<1 ∧
      (∀ x∈A,x.rate<l) ∧ (∀ y∈B,u≤y.rate) := by
  classical
  obtain ⟨l,u,hsl,hl,hlu,hu,hAp,hBp⟩:=separating_finite_rates s
    (A.image WideProbe.rate) (B.image WideProbe.rate) hs hs1
    (by rintro x hx; obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx; exact hA z hz)
    (by rintro x hx; obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx; exact hB z hz)
    (by intro x hx y hy
        obtain ⟨X,hX,rfl⟩:=Finset.mem_image.mp hx
        obtain ⟨Y,hY,rfl⟩:=Finset.mem_image.mp hy
        exact hAB X hX Y hY)
  refine ⟨l,(l+u)/2,hsl,hl,by linarith,by linarith,?_,?_⟩
  · intro x hx; exact hAp _ (Finset.mem_image_of_mem _ hx)
  · intro y hy
    have h:=hBp _ (Finset.mem_image_of_mem _ hy)
    linarith

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.WideProbe.den_pos
#print axioms ATGPaperIIIActualMixedCut.WideProbe.rate_pos
#print axioms ATGPaperIIIActualMixedCut.WideProbe.rate_le_one
#print axioms ATGPaperIIIActualMixedCut.WideProbe.rate_eq_one
#print axioms ATGPaperIIIActualMixedCut.wide_H_down
#print axioms ATGPaperIIIActualMixedCut.wide_B_down
#print axioms ATGPaperIIIActualMixedCut.wide_B_to_H
#print axioms ATGPaperIIIActualMixedCut.wide_H_omit
#print axioms ATGPaperIIIActualMixedCut.choose_wide_band
