import GuardedDualScaleChoice

namespace ATG.GuardedDualPrograms
open ATGPaperIIITrace ATG.GuardedRationalScales ATG.GuardedResourcePrograms
open ATG.NonstandardArithmetic Filter
noncomputable section

theorem rate_scale_both (a d k : Nat) (hd : 0<d) (hk : 0<k) :
    rate (a*k) (d*k)=rate a d := by
  apply le_antisymm
  · exact (rate_le_iff (Nat.mul_pos hd hk) hd).mpr (by ring_nf; exact le_rfl)
  · exact (rate_le_iff hd (Nat.mul_pos hd hk)).mpr (by ring_nf; exact le_rfl)

/-- Choose both independent source and target slack exponents with one
    common physical host scale, using rational density four times. -/
theorem dual_slack_exponents {s t u v : ℝ}
    (hs : 0≤s) (ht : 0≤t) (hsu : s<u) (htv : t<v) (hu : u≤1) (hv : v≤1) :
    ∃ L A B C E : Nat,0<L ∧ 1≤A ∧ A<B ∧ B<L ∧ 1≤C ∧ C<E ∧ E<L ∧
      s<rate A L ∧ rate B L<u ∧ t<rate C L ∧ rate E L<v := by
  obtain ⟨a,d,ha,hd,had,hsA,hAu⟩:=exists_rate_between hs hsu hu
  obtain ⟨b,e,hb,he,hbe,hAB,hBu⟩:=exists_rate_between (rate_pos ha hd).le hAu hu
  obtain ⟨c,f,hc,hf,hcf,htC,hCv⟩:=exists_rate_between ht htv hv
  obtain ⟨g,j,hg,hj,hgj,hCE,hEv⟩:=exists_rate_between (rate_pos hc hf).le hCv hv
  let L:=d*e*f*j
  let A:=a*(e*f*j)
  let B:=b*(d*f*j)
  let C:=c*(d*e*j)
  let E:=g*(d*e*f)
  have hL : 0<L := by dsimp [L]; positivity
  have hA : rate A L=rate a d := by
    have h : L=d*(e*f*j) := by dsimp [L];ring
    rw [h]; exact rate_scale_both a d _ hd (by positivity)
  have hB : rate B L=rate b e := by
    have h : L=e*(d*f*j) := by dsimp [L];ring
    rw [h]; exact rate_scale_both b e _ he (by positivity)
  have hC : rate C L=rate c f := by
    have h : L=f*(d*e*j) := by dsimp [L];ring
    rw [h]; exact rate_scale_both c f _ hf (by positivity)
  have hE : rate E L=rate g j := by
    have h : L=j*(d*e*f) := by dsimp [L];ring
    rw [h]; exact rate_scale_both g j _ hj (by positivity)
  refine ⟨L,A,B,C,E,hL,by dsimp [A]; exact Nat.mul_pos ha (by positivity),?_,?_,by dsimp [C]; exact Nat.mul_pos hc (by positivity),?_,?_,?_,?_,?_,?_⟩
  · have hh : rate A L<rate B L := by rwa [hA,hB]
    have := (rate_lt_iff hL hL).mp hh
    exact Nat.lt_of_mul_lt_mul_right this
  · have hh : rate B L<rate L L := by
      rw [hB]
      have h : rate L L=1 := by unfold rate; exact div_self (by exact_mod_cast hL.ne')
      rw [h]; exact rate_proper he hbe
    exact Nat.lt_of_mul_lt_mul_right ((rate_lt_iff hL hL).mp hh)
  · have hh : rate C L<rate E L := by rwa [hC,hE]
    exact Nat.lt_of_mul_lt_mul_right ((rate_lt_iff hL hL).mp hh)
  · have hh : rate E L<rate L L := by
      rw [hE]
      have h : rate L L=1 := by unfold rate; exact div_self (by exact_mod_cast hL.ne')
      rw [h]; exact rate_proper hj hgj
    exact Nat.lt_of_mul_lt_mul_right ((rate_lt_iff hL hL).mp hh)
  · rwa [hA]
  · rwa [hB]
  · rwa [hC]
  · rwa [hE]

/-- Real dual parameters, with the native general cap at the minimum of
    the two prime caps. Both characteristic compilers charge exactly their
    opposite-prime cap. -/
def rationalDual (p q L A B C E : Nat) : DualParams :=
  ⟨p,q,groupLength p B L,groupLength q E L,hostCap A L,hostCap C L,
    fun n=>min (hostCap A L n) (hostCap C L n)⟩

theorem rationalDual_small (p q L A B C E n : Nat) :
    smallCap (rationalDual p q L A B C E) true n=hostCap A L n ∧
    smallCap (rationalDual p q L A B C E) false n=hostCap C L n := by
  simp [rationalDual,smallCap,max_eq_left (min_le_left ..),max_eq_left (min_le_right ..)]

theorem rationalDual_caps (p q L A B C E : Nat) {s t h : ℝ}
    (hL : 0<L) (hs : s<rate A L) (ht : t<rate C L) (hh₁ : h≤s) (hh₂ : h≤t) :
    let P:=rationalDual p q L A B C E
    (∀ a d : Nat,0<a → 0<d → a<d → rate a d<s → NumericalCap (commonHost L) P.capP a d) ∧
    (∀ a d : Nat,0<a → 0<d → a<d → rate a d<t → NumericalCap (commonHost L) P.capQ a d) ∧
    (∀ a d : Nat,0<a → 0<d → a<d → rate a d<h → NumericalCap (commonHost L) P.capNative a d) := by
  dsimp [rationalDual]
  have h1 (a d : Nat) (hd : 0<d) (hr : rate a d<s) :
      NumericalCap (commonHost L) (hostCap A L) a d :=
    commonHost_cap hL hd (by simpa [Nat.mul_comm] using (rate_lt_iff hd hL).mp (hr.trans hs))
  have h2 (a d : Nat) (hd : 0<d) (hr : rate a d<t) :
      NumericalCap (commonHost L) (hostCap C L) a d :=
    commonHost_cap hL hd (by simpa [Nat.mul_comm] using (rate_lt_iff hd hL).mp (hr.trans ht))
  refine ⟨fun a d _ hd _ hr=>h1 a d hd hr,fun a d _ hd _ hr=>h2 a d hd hr,?_⟩
  intro a d ha hd had hr D
  filter_upwards [h1 a d hd (hr.trans_le hh₁) D,h2 a d hd (hr.trans_le hh₂) D] with i hP hQ
  intro r x hx hg
  exact le_min (hP r x hx hg) (hQ r x hx hg)

theorem rationalDual_total_blocks (p q L A B C E t : Nat) (hB : 1≤B) (hBL : B<L)
    (hE : 1≤E) (hEL : E<L) (ht : max (p+3) (q+3)≤t) :
    (rationalDual p q L A B C E).leftN (2^(t^L))+
    (rationalDual p q L A B C E).rightN (2^(t^L))≤2^(t^L)+2 := by
  change groupLength p B L (2^(t^L))+groupLength q E L (2^(t^L))≤_
  rw [groupLength_at (by omega : 0<L),groupLength_at (by omega : 0<L)]
  have h1:=groupLength_bound (m:=p) hB hBL ((le_max_left ..).trans ht)
  have h2:=groupLength_bound (m:=q) hE hEL ((le_max_right ..).trans ht)
  omega

#print axioms rate_scale_both
#print axioms dual_slack_exponents
#print axioms rationalDual_small
#print axioms rationalDual_caps
#print axioms rationalDual_total_blocks
end
end ATG.GuardedDualPrograms
