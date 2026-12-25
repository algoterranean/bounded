import GuardedTwoCoordinate
import Mathlib.Data.Real.Archimedean

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIModNative PaperI.Native
noncomputable section

def rate (a d : Nat) : ℝ := (a:ℝ)/d

theorem rate_le_iff {a d b e : Nat} (hd : 0<d) (he : 0<e) :
    rate a d≤rate b e ↔ a*e≤b*d := by
  unfold rate
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast he)]
  exact_mod_cast Iff.rfl

theorem rate_lt_iff {a d b e : Nat} (hd : 0<d) (he : 0<e) :
    rate a d<rate b e ↔ a*e<b*d := by
  unfold rate
  rw [div_lt_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast he)]
  exact_mod_cast Iff.rfl

theorem rate_pos {a d : Nat} (ha : 0<a) (hd : 0<d) : 0<rate a d := by
  unfold rate
  positivity

theorem rate_proper {a d : Nat} (hd : 0<d) (ha : a<d) : rate a d<1 := by
  unfold rate
  apply (div_lt_one (by exact_mod_cast hd)).mpr
  exact_mod_cast ha

theorem exists_rate_between {x y : ℝ} (hx : 0≤x) (hxy : x<y) (hy : y≤1) :
    ∃ a d : Nat,0<a ∧ 0<d ∧ a<d ∧ x<rate a d ∧ rate a d<y := by
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hxy
  have hq : 0<q := by exact_mod_cast (lt_of_le_of_lt hx hq₁)
  have hnum := Rat.num_pos.mpr hq
  have hpos : 0<q.num.toNat := by omega
  let a := q.num.toNat
  have hcast : rate a q.den=(q:ℝ) := by
    unfold rate a
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnum.le)
  have hproper : a<q.den := by
    have hh : rate a q.den<1 := hcast ▸ (hq₂.trans_le hy)
    unfold rate at hh
    exact_mod_cast (div_lt_one (by exact_mod_cast q.pos)).mp hh
  exact ⟨a,q.den,hpos,q.pos,hproper,by rwa [hcast],by rwa [hcast]⟩

structure RationalPoint where
  a : Nat
  d : Nat
  b : Nat
  e : Nat
  ha : 0<a
  hd : 0<d
  hb : 0<b
  he : 0<e
  had : a<d
  hbe : b<e
  hba : b*d≤a*e

def RationalPoint.first (u : RationalPoint) := rate u.a u.d
def RationalPoint.second (u : RationalPoint) := rate u.b u.e
def RationalPoint.theory (p : Nat) (u : RationalPoint) := rationalK p u.a u.d u.b u.e

theorem pointAbove {s t x y : ℝ} (hst : t≤s) (hs : s<1) (hx₀ : 0≤x) (hy₀ : 0≤y)
    (hx : x<s) (hy : y<t) :
    ∃ u : RationalPoint, x<u.first ∧ y<u.second ∧ u.first<s ∧ u.second<t := by
  obtain ⟨b,e,hb,he,hbe,hby,hbt⟩ := exists_rate_between hy₀ hy (hst.trans hs.le)
  have hx' : max x (rate b e)<s := max_lt hx (hbt.trans_le hst)
  obtain ⟨a,d,ha,hd,had,hax,has⟩ := exists_rate_between
    (hx₀.trans (le_max_left _ _)) hx' hs.le
  have hba := (rate_le_iff he hd).mp ((le_max_right x _).trans hax.le)
  exact ⟨⟨a,d,b,e,ha,hd,hb,he,had,hbe,hba⟩,(le_max_left _ _).trans_lt hax,hby,has,hbt⟩

theorem pointMonotone (p : Nat) (u v : RationalPoint)
    (huv : u.first≤v.first) (huv' : u.second≤v.second) (z : FullFormula)
    (hz : Provable (u.theory p) z) : Provable (v.theory p) z :=
  rationalK_mono p u.hd u.he ((rate_le_iff u.hd v.hd).mp huv)
    ((rate_le_iff u.he v.he).mp huv') z hz

/-- Literal theory from the union of all rational points strictly beneath
the two real coordinates. -/
def realCut (p : Nat) (s t : ℝ) (z : FullFormula) : Prop :=
  ∃ u : RationalPoint,u.first<s ∧ u.second<t ∧ u.theory p z

theorem finitePointSupport (p : Nat) {s t : ℝ} (ht : 0<t) (hst : t≤s) (hs : s<1)
    (L : List FullFormula) (hL : ∀ z∈L,realCut p s t z) :
    ∃ u : RationalPoint,u.first<s ∧ u.second<t ∧ ∀ z∈L,Provable (u.theory p) z := by
  induction L with
  | nil =>
    obtain ⟨u,_,_,h₁,h₂⟩ := pointAbove hst hs (x:=0) (y:=0) le_rfl le_rfl (ht.trans_le hst) ht
    exact ⟨u,h₁,h₂,by simp⟩
  | cons z L ih =>
    obtain ⟨u,hu₁,hu₂,hu⟩ := hL z (by simp)
    obtain ⟨v,hv₁,hv₂,hv⟩ := ih (fun z hz=>hL z (by simp [hz]))
    obtain ⟨w,hw₁,hw₂,hw₃,hw₄⟩ := pointAbove hst hs
      ((rate_pos u.ha u.hd).le.trans (le_max_left u.first v.first))
      ((rate_pos u.hb u.he).le.trans (le_max_left u.second v.second))
      (max_lt hu₁ hv₁) (max_lt hu₂ hv₂)
    refine ⟨w,hw₃,hw₄,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact pointMonotone p u w ((le_max_left _ _).trans hw₁.le)
        ((le_max_left _ _).trans hw₂.le) _ (.axiomOf hu)
    · exact pointMonotone p v w ((le_max_right _ _).trans hw₁.le)
        ((le_max_right _ _).trans hw₂.le) _ (hv _ hy)

theorem realCut_finiteProof (p : Nat) {s t : ℝ} (ht : 0<t) (hst : t≤s) (hs : s<1)
    (z : FullFormula) (hz : Provable (realCut p s t) z) :
    ∃ u : RationalPoint,u.first<s ∧ u.second<t ∧ Provable (u.theory p) z := by
  obtain ⟨L,hL,hder⟩ := derives_finite_support hz
  obtain ⟨u,h₁,h₂,hu⟩ := finitePointSupport p ht hst hs L hL
  exact ⟨u,h₁,h₂,derives_replace hu hder⟩

theorem realCut_mod_spectrum (p : Nat) [Fact p.Prime] {s t : ℝ}
    (ht : 0<t) (hst : t≤s) (hs : s<1) {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (realCut p s t) (guardedNativeGrant a d p) ↔ rate a d<s := by
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨u,hu₁,hu₂,hu⟩ := realCut_finiteProof p ht hst hs _ h
    exact rationalK_omit_mod p u.ha u.hd u.he hd u.hba
      ((rate_lt_iff u.hd hd).mp (hu₁.trans_le hbad)) had hu
  · intro h
    obtain ⟨u,hu₁,_,hu₃,hu₄⟩ := pointAbove hst hs (rate_pos ha hd).le (y:=0) le_rfl h ht
    have hx : Provable (rationalK p a d u.b u.e) (guardedNativeGrant a d p) :=
      .axiomOf (Or.inl (Or.inr (Or.inr ⟨0,by simp⟩)))
    have hy := rationalK_mono p hd u.he ((rate_le_iff hd u.hd).mp hu₁.le)
      (Nat.le_refl _) _ hx
    exact derives_mono (fun z hz=>⟨u,hu₃,hu₄,hz⟩) hy

theorem realCut_fixed_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) {s t : ℝ}
    (ht : 0<t) (hst : t≤s) (hs : s<1) {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (realCut p s t) (fixedPrefixGrant a d (markedCode q) (modCode q)) ↔ rate a d<t := by
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨u,hu₁,hu₂,hu⟩ := realCut_finiteProof p ht hst hs _ h
    exact rationalK_omit_fixed p q hpq u.hb u.he hd
      ((rate_lt_iff u.he hd).mp (hu₂.trans_le hbad)) had hu
  · intro h
    obtain ⟨u,_,hu₂,hu₃,hu₄⟩ := pointAbove hst hs (x:=0) le_rfl (rate_pos ha hd).le
      (ht.trans_le hst) h
    have hx : Provable (rationalK p u.a u.d a d) (fixedPrefixGrant a d (markedCode q) (modCode q)) :=
      .axiomOf (Or.inr ⟨_,_,modCode_valid q (Fact.out : q.Prime).pos,rfl⟩)
    have hy := rationalK_mono p u.hd hd (Nat.le_refl _) ((rate_le_iff hd u.he).mp hu₂.le) _ hx
    exact derives_mono (fun z hz=>⟨u,hu₃,hu₄,hz⟩) hy

#print axioms rate_le_iff
#print axioms rate_lt_iff
#print axioms exists_rate_between
#print axioms pointAbove
#print axioms finitePointSupport
#print axioms realCut_finiteProof
#print axioms realCut_mod_spectrum
#print axioms realCut_fixed_spectrum
end
end ATG.GuardedResourcePrograms
