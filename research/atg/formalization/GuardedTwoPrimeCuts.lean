import GuardedBareParetoClosure

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATGPaperIIIModNative PaperI.Native
noncomputable section

/-- Paper III Rev941 exact mixed-prime order, at fixed general
baseline; actual bare old-language axiom set with fixed-code grants.
No TrueFact enrichment or unrestricted prime oracle in this definition. -/
def twoPrimeCut (p q : Nat) (s t b : ℝ) (z : FullFormula) : Prop :=
  V0.Axiom z ∨
  (∃ a d k : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<s ∧ z=guardedNativeGrant a d (p^(k+1))) ∨
  (∃ a d k : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<t ∧ z=guardedNativeGrant a d (q^(k+1))) ∨
  (∃ a d : Nat,∃ E C,0<a ∧ 0<d ∧ a<d ∧ rate a d<b ∧
    parseMarked .search E=some C ∧ z=fixedPrefixGrant a d E C)

theorem twoPrimeCut_swap (p q : Nat) (s t b : ℝ) (z : FullFormula) :
    twoPrimeCut p q s t b z ↔ twoPrimeCut q p t s b z := by
  unfold twoPrimeCut
  constructor <;> intro h <;> rcases h with hv|hp|hq|hb
  all_goals first | exact Or.inl hv | exact Or.inr (Or.inr (Or.inl hp)) | exact Or.inr (Or.inl hq) | exact Or.inr (Or.inr (Or.inr hb))

theorem twoPrime_ax_into_upperAug (p q : Nat) [Fact p.Prime] {s t b : ℝ}
    (hs : 0<s) (hs1 : s≤1) (hb : b≤s)
    (z : FullFormula) (hz : twoPrimeCut p q s t b z) :
    ∃ a d : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<s ∧ Provable (upperAug q a d) z := by
  rcases hz with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,E,C,ha,hd,had,hr,hE,rfl⟩
  · obtain ⟨a,d,ha,hd,had,_,hr⟩ := exists_rate_between (x:=0) le_rfl hs hs1
    exact ⟨a,d,ha,hd,had,hr,.axiomOf (Or.inl (Or.inl hv))⟩
  · exact ⟨a,d,ha,hd,had,hr,.axiomOf (Or.inr ⟨_,Nat.pow_pos (Fact.out : p.Prime).pos,rfl⟩)⟩
  · obtain ⟨a',d',ha',hd',had',_,hr'⟩ := exists_rate_between (x:=0) le_rfl hs hs1
    exact ⟨a',d',ha',hd',had',hr',.impI (.axiomOf (Or.inl (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩)))))⟩
  · exact ⟨a,d,ha,hd,had,hr.trans_le hb,.axiomOf (Or.inl (Or.inr (Or.inr (Or.inr ⟨E,C,hE,rfl⟩))))⟩

theorem twoPrime_support_into_upperAug (p q : Nat) [Fact p.Prime] {s t b : ℝ}
    (hs : 0<s) (hs1 : s≤1) (hb : b≤s)
    (L : List FullFormula) (hL : ∀ z∈L,twoPrimeCut p q s t b z) :
    ∃ a d : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<s ∧
      ∀ z∈L,Provable (upperAug q a d) z := by
  induction L with
  | nil =>
    obtain ⟨a,d,ha,hd,had,_,hr⟩ := exists_rate_between (x:=0) le_rfl hs hs1
    exact ⟨a,d,ha,hd,had,hr,by simp⟩
  | cons z L ih =>
    obtain ⟨a,d,ha,hd,had,hr,hz⟩ :=
      twoPrime_ax_into_upperAug p q hs hs1 hb z (hL z (by simp))
    obtain ⟨c,e,hc,he,hce,hr',hrest⟩ := ih (fun w hw=>hL w (by simp [hw]))
    by_cases h : rate a d≤rate c e
    · refine ⟨c,e,hc,he,hce,hr',?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact upperAug_mono q hd ((rate_le_iff hd he).mp h) _ hz
      · exact hrest _ hw
    · refine ⟨a,d,ha,hd,had,hr,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hz
      · exact upperAug_mono q he ((rate_le_iff he hd).mp (le_of_not_ge h)) _ (hrest _ hw)

theorem twoPrime_proof_into_upperAug (p q : Nat) [Fact p.Prime] {s t b : ℝ}
    (hs : 0<s) (hs1 : s≤1) (hb : b≤s)
    (z : FullFormula) (hz : Provable (twoPrimeCut p q s t b) z) :
    ∃ a d : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<s ∧ Provable (upperAug q a d) z := by
  obtain ⟨L,hL,hder⟩ := derives_finite_support hz
  obtain ⟨a,d,ha,hd,had,hr,hu⟩ := twoPrime_support_into_upperAug p q hs hs1 hb L hL
  exact ⟨a,d,ha,hd,had,hr,derives_replace hu hder⟩

theorem twoPrime_first_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {s t b : ℝ} (hs : 0<s) (hs1 : s≤1) (hb : b≤s)
    {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (twoPrimeCut p q s t b) (guardedNativeGrant a d p) ↔ rate a d<s := by
  constructor
  · intro hz
    by_contra! hbad
    obtain ⟨c,e,hc,he,hce,hr,hproof⟩ :=
      twoPrime_proof_into_upperAug p q hs hs1 hb _ hz
    exact (upperAug_strict q p (Ne.symm hpq) hc he hd
      ((rate_lt_iff he hd).mp (hr.trans_le hbad)) had).2.1 hproof
  · intro h
    exact .axiomOf (Or.inr (Or.inl ⟨a,d,0,ha,hd,had,h,by simp⟩))

theorem twoPrime_second_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {s t b : ℝ} (ht : 0<t) (ht1 : t≤1) (hb : b≤t)
    {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (twoPrimeCut p q s t b) (guardedNativeGrant a d q) ↔ rate a d<t := by
  have H := twoPrime_first_spectrum q p (Ne.symm hpq) (s:=t) (t:=s) ht ht1 hb ha hd had
  constructor
  · intro h
    exact H.mp (derives_mono (fun z hz=>(twoPrimeCut_swap p q s t b z).mp hz) h)
  · intro h
    exact derives_mono (fun z hz=>(twoPrimeCut_swap p q s t b z).mpr hz) (H.mpr h)

theorem twoPrime_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T b : ℝ} (hs : 0<s) (ht : 0<t) (hS : 0<S) (hT : 0<T)
    (hs1 : s≤1) (ht1 : t≤1) (hS1 : S≤1) (hT1 : T≤1)
    (hbs : b≤s) (hbt : b≤t) (hbS : b≤S) (hbT : b≤T) :
    (∀ z,Provable (twoPrimeCut p q s t b) z → Provable (twoPrimeCut p q S T b) z) ↔ s≤S ∧ t≤T := by
  constructor
  · intro H
    constructor
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hlo,hhi⟩ := exists_rate_between hS.le hbad hs1
      exact (not_lt_of_ge hlo.le) ((twoPrime_first_spectrum p q hpq hS hS1 hbS ha hd had).mp
        (H _ ((twoPrime_first_spectrum p q hpq hs hs1 hbs ha hd had).mpr hhi)))
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hlo,hhi⟩ := exists_rate_between hT.le hbad ht1
      exact (not_lt_of_ge hlo.le) ((twoPrime_second_spectrum p q hpq hT hT1 hbT ha hd had).mp
        (H _ ((twoPrime_second_spectrum p q hpq ht ht1 hbt ha hd had).mpr hhi)))
  · rintro ⟨h₁,h₂⟩ z hz
    apply derives_mono _ hz
    intro w hw
    rcases hw with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le h₁,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le h₂,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩))

#print axioms twoPrimeCut_swap
#print axioms twoPrime_ax_into_upperAug
#print axioms twoPrime_support_into_upperAug
#print axioms twoPrime_proof_into_upperAug
#print axioms twoPrime_first_spectrum
#print axioms twoPrime_second_spectrum
#print axioms twoPrime_order
end
end ATG.GuardedResourcePrograms
