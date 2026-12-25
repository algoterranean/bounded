import PaperIIIActualMixedCut

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open ATGPaperIIIInterpreterStageOrder ATGPaperIIICNBareNative
noncomputable section

/-- Bare V0 internal projection and product composition for the precise
    native trace grants, promoted to deductive theorems by actual completeness. -/
theorem provable_mod_product (T : Theory) (HV : ∀ z,V0.Axiom z→T z)
    (m k a d : Nat) (hm:0<m) (hk:0<k) :
    Provable T (guardedNativeGrant a d (m*k)) ↔
      Provable T (guardedNativeGrant a d m) ∧ Provable T (guardedNativeGrant a d k) := by
  constructor
  · intro H
    constructor
    · apply (literal_complete _ _).mpr
      intro M HM
      exact ((pureNative_product M (fun z hz=>HM z (HV z hz)) m k a d hm hk).mp
        ((literal_complete _ _).mp H M HM)).1
    · apply (literal_complete _ _).mpr
      intro M HM
      exact ((pureNative_product M (fun z hz=>HM z (HV z hz)) m k a d hm hk).mp
        ((literal_complete _ _).mp H M HM)).2
  · rintro ⟨H,K⟩
    apply (literal_complete _ _).mpr
    intro M HM
    exact (pureNative_product M (fun z hz=>HM z (HV z hz)) m k a d hm hk).mpr
      ⟨(literal_complete _ _).mp H M HM,(literal_complete _ _).mp K M HM⟩

theorem provable_mod_weaken (T : Theory) (HV : ∀ z,V0.Axiom z→T z)
    (m a d c e : Nat) (hm:0<m) (hd:0<d) (hc:a*e≤c*d)
    (H:Provable T (guardedNativeGrant c e m)) :
    Provable T (guardedNativeGrant a d m) := by
  apply (literal_complete _ _).mpr
  intro M HM
  exact pureNative_order M (fun z hz=>HM z (HV z hz)) m a d c e hm hd hc
    ((literal_complete _ _).mp H M HM)

theorem provable_B_weaken (T : Theory) (HV : ∀ z,V0.Axiom z→T z)
    (a d c e : Nat) (hd:0<d) (hc:a*e≤c*d) (H:Provable T (BGrant c e)) :
    Provable T (BGrant a d) := by
  apply (literal_complete _ _).mpr
  intro M HM
  exact B_grant_order M (fun z hz=>HM z (HV z hz)) a d c e hd hc
    ((literal_complete _ _).mp H M HM)

theorem mixedCut_first_power_full (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (k:Nat) {s t b:ℝ} (hs:0<s) (hs1:s<1) (hb:b≤s)
    {a d:Nat} (ha:0<a) (had:a≤d) :
    Provable (mixedCut p q s t b) (guardedNativeGrant a d (p^(k+1))) ↔ rate a d<s := by
  have hd : 0<d:=ha.trans_le had
  rcases lt_or_eq_of_le had with hl|rfl
  · exact mixedCut_first_power_spectrum p q hpq k hs hs1.le hb ha hd hl
  · have he : rate a a=1 := by unfold rate; exact div_self (by exact_mod_cast (Nat.ne_of_gt ha))
    rw [he]
    constructor
    · intro H
      obtain ⟨c,e,hc,he,hce,hlo,hhi⟩ := exists_rate_between hs.le hs1 le_rfl
      have hb' : c*a≤a*e := by nlinarith [Nat.mul_le_mul_left a hce.le]
      have HW:=provable_mod_weaken _ (fun z hz=>Or.inl hz) (p^(k+1)) c e a a
        (Nat.pow_pos (Fact.out : p.Prime).pos) he hb' H
      exact False.elim ((not_lt_of_ge hlo.le)
        ((mixedCut_first_power_spectrum p q hpq k hs hs1.le hb hc he hce).mp HW))
    · intro H; exact (not_lt_of_ge hs1.le H).elim

theorem mixedCut_second_power_full (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (k:Nat) {s t b:ℝ} (ht:0<t) (ht1:t<1) (hb:b≤t)
    {a d:Nat} (ha:0<a) (had:a≤d) :
    Provable (mixedCut p q s t b) (guardedNativeGrant a d (q^(k+1))) ↔ rate a d<t := by
  have hd : 0<d:=ha.trans_le had
  rcases lt_or_eq_of_le had with hl|rfl
  · exact mixedCut_second_power_spectrum p q hpq k ht ht1.le hb ha hd hl
  · have he : rate a a=1 := by unfold rate; exact div_self (by exact_mod_cast (Nat.ne_of_gt ha))
    rw [he]
    constructor
    · intro H
      obtain ⟨c,e,hc,he,hce,hlo,hhi⟩ := exists_rate_between ht.le ht1 le_rfl
      have hb' : c*a≤a*e := by nlinarith [Nat.mul_le_mul_left a hce.le]
      have HW:=provable_mod_weaken _ (fun z hz=>Or.inl hz) (q^(k+1)) c e a a
        (Nat.pow_pos (Fact.out : q.Prime).pos) he hb' H
      exact False.elim ((not_lt_of_ge hlo.le)
        ((mixedCut_second_power_spectrum p q hpq k ht ht1.le hb hc he hce).mp HW))
    · intro H; exact (not_lt_of_ge ht1.le H).elim

/-- Exact composite-modular spectrum, including the index-one boundary.
    No independence assumption on p/q scans or joint-model premise. -/
theorem mixedCut_composite_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (k l:Nat) {s t b:ℝ} (hs:0<s) (ht:0<t) (hs1:s<1) (ht1:t<1)
    (hbs:b≤s) (hbt:b≤t) {a d:Nat} (ha:0<a) (had:a≤d) :
    Provable (mixedCut p q s t b) (guardedNativeGrant a d (p^(k+1)*q^(l+1))) ↔
      rate a d<min s t := by
  rw [provable_mod_product (mixedCut p q s t b) (fun z hz=>Or.inl hz) (p^(k+1)) (q^(l+1)) a d
    (Nat.pow_pos (Fact.out : p.Prime).pos) (Nat.pow_pos (Fact.out : q.Prime).pos),
    mixedCut_first_power_full p q hpq k hs hs1 hbs ha had,
    mixedCut_second_power_full p q hpq l ht ht1 hbt ha had,lt_min_iff]

theorem mixedCut_B_bounds_full (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t b : ℝ} (hs:0<s) (ht:0<t) (hs1:s<1) (ht1:t<1)
    (hbs:b≤s) (hbt:b≤t) {a d : Nat} (ha:0<a) (had:a≤d) :
    (rate a d<b → Provable (mixedCut p q s t b) (BGrant a d)) ∧
    (Provable (mixedCut p q s t b) (BGrant a d) → rate a d<min s t) := by
  have hd:0<d:=ha.trans_le had
  rcases lt_or_eq_of_le had with hl|rfl
  · exact mixedCut_B_bounds p q hpq hs ht hs1.le ht1.le hbs hbt ha hd hl
  · have he : rate a a=1 := by unfold rate; exact div_self (by exact_mod_cast (Nat.ne_of_gt ha))
    rw [he]
    constructor
    · intro H; exact False.elim (not_lt_of_ge (hbs.trans hs1.le) H)
    · intro H
      have hmin : min s t<1 := (min_le_left _ _).trans_lt hs1
      obtain ⟨c,e,hc,he,hce,hlo,hhi⟩ := exists_rate_between (le_min hs.le ht.le) hmin le_rfl
      have hb' : c*a≤a*e := by nlinarith [Nat.mul_le_mul_left a hce.le]
      have HW:=provable_B_weaken _ (fun z hz=>Or.inl hz) c e a a he hb' H
      exact False.elim ((not_lt_of_ge hlo.le)
        ((mixedCut_B_bounds p q hpq hs ht hs1.le ht1.le hbs hbt hc he hce).2 HW))

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.provable_mod_product
#print axioms ATGPaperIIIActualMixedCut.provable_mod_weaken
#print axioms ATGPaperIIIActualMixedCut.provable_B_weaken
#print axioms ATGPaperIIIActualMixedCut.mixedCut_first_power_full
#print axioms ATGPaperIIIActualMixedCut.mixedCut_second_power_full
#print axioms ATGPaperIIIActualMixedCut.mixedCut_composite_spectrum
#print axioms ATGPaperIIIActualMixedCut.mixedCut_B_bounds_full
