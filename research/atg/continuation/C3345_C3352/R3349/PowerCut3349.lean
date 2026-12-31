import PositiveBridge3321
namespace ATG.PAResearch.R3349
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3321
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3261
open ATG.TwoSorted
variable (A : Arithmetic.{0}) (P : ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "pw" => powRun A P
def Down3349 (J : A.α → Prop) := ∀ x y, leP A x y → J y → J x
def TotalPower3349 (J : A.α → Prop) (k : A.α) :=
  ∀ x, J x → ∃ t, J t ∧ leP A (pw x k) t
def ExpCut3349 (I : A.α → Prop) (x : A.α) :=
  ∃ b, I b ∧ leP A x (pw (twoA A) b)

include P in
theorem two_ge_one3349 : leP A (oneA A) (twoA A) :=
  lt_le A _ _ (lt_self_succ A C _)

theorem two_power_pos3349(k:A.α) : ltP A A.zero (pw (twoA A) k) := by
  apply lt_le_trans A C _ (oneA A) _
  · exact succ_pos A C _
  · have h:=powerExpMono3321 A P (twoA A) A.zero k (two_ge_one3349 A P) (zero_le A C _)
    rw [power_zero] at h
    exact h

theorem two_power_strict3349(k l:A.α)(h:ltP A k l):
    ltP A (pw (twoA A) k) (pw (twoA A) l) := by
  have hk:leP A (A.succ k) l := (succ_le_lt A C _ _).mpr h
  apply lt_le_trans A C _ (pw (twoA A) (A.succ k)) _
  · rw [power_succ]
    have hstep := mul_lt_mono_left A C (oneA A) (twoA A)
      (pw (twoA A) k) (two_power_pos3349 A P k) (lt_self_succ A C (oneA A))
    rw [mul_comm A C (pw (twoA A) k) (oneA A), one_mul A C,
        mul_comm A C (pw (twoA A) k) (twoA A)] at hstep
    exact hstep
  · exact powerExpMono3321 A P (twoA A) _ _ (two_ge_one3349 A P) hk

theorem two_power_reflect3349(k l:A.α)(h:leP A (pw (twoA A) k) (pw (twoA A) l)):
    leP A k l := by
  apply not_lt_le A C
  intro hn
  exact lt_not_le A C _ _ (two_power_strict3349 A P l k hn) h

theorem power_cut_mul3349(J:A.α→Prop)(k l:A.α)
    (hk:TotalPower3349 A P J k)(hl:TotalPower3349 A P J l):
    TotalPower3349 A P J (A.mul k l) := by
  intro x hx
  obtain ⟨t,ht,hxt⟩:=hk x hx
  obtain ⟨u,hu,htu⟩:=hl t ht
  refine ⟨u,hu,?_⟩
  rw [powerCompose3321 A P k l x]
  exact le_trans A C _ _ _ (powerBaseMono3321 A P _ _ l hxt) htu

theorem power_cut_add3349(J:A.α→Prop)(hJ:∀ x y,J x→J y→J (A.mul x y))(k l:A.α)
    (hk:TotalPower3349 A P J k)(hl:TotalPower3349 A P J l):
    TotalPower3349 A P J (A.add k l) := by
  intro x hx
  obtain ⟨t,ht,hxt⟩:=hk x hx
  obtain ⟨u,hu,hxu⟩:=hl x hx
  refine ⟨A.mul t u,hJ t u ht hu,?_⟩
  rw [power_add]
  exact le_trans A C _ (A.mul t (pw x l)) _
    (by simpa only [mul_comm A C] using mul_mono_left A C _ _ (pw x l) hxt)
    (mul_mono_left A C _ _ t hxu)

theorem exp_cut_down3349(I:A.α→Prop):Down3349 A (ExpCut3349 A P I) := by
  intro x y hxy
  rintro ⟨b,hb,hy⟩
  exact ⟨b,hb,le_trans A C _ _ _ hxy hy⟩

theorem exp_cut_mul3349(I:A.α→Prop)
    (hi:∀ x y,I x→I y→I (A.add x y)):
    ∀ x y,ExpCut3349 A P I x→ExpCut3349 A P I y→ExpCut3349 A P I (A.mul x y) := by
  rintro x y ⟨b,hb,hx⟩ ⟨c,hc,hy⟩
  refine ⟨A.add b c,hi b c hb hc,?_⟩
  rw [power_add]
  exact le_trans A C _ (A.mul (pw (twoA A) b) y) _
    (by simpa only [mul_comm A C] using mul_mono_left A C _ _ y hx)
    (mul_mono_left A C _ _ (pw (twoA A) b) hy)

theorem power_cut_zero3349(J:A.α→Prop)(h1:J (oneA A)):
    TotalPower3349 A P J A.zero := by
  intro x hx
  exact ⟨oneA A,h1,by rw [power_zero];exact le_refl A C _⟩

theorem power_cut_succ3349(J:A.α→Prop)
    (hm:∀ x y,J x→J y→J (A.mul x y))(k:A.α)
    (hk:TotalPower3349 A P J k):TotalPower3349 A P J (A.succ k) := by
  intro x hx
  obtain ⟨t,ht,hxt⟩:=hk x hx
  refine ⟨A.mul x t,hm x t hx ht,?_⟩
  rw [power_succ]
  exact mul_mono_left A C _ _ x hxt

theorem power_cut_down3349(J:A.α→Prop)(h1:J (oneA A))(k l:A.α)
    (hkl:leP A k l)(hl:TotalPower3349 A P J l):
    TotalPower3349 A P J k := by
  intro x hx
  rcases le_total A C (oneA A) x with h|h
  · obtain ⟨t,ht,hp⟩:=hl x hx
    exact ⟨t,ht,le_trans A C _ _ _ (powerExpMono3321 A P x k l h hkl) hp⟩
  · obtain ⟨t,ht,hp⟩:=hl (oneA A) h1
    exact ⟨t,ht,le_trans A C _ _ _
      (powerBaseMono3321 A P x (oneA A) k h)
      (le_trans A C _ _ _ (powerExpMono3321 A P (oneA A) k l (le_refl A C _) hkl) hp)⟩

-- In an actual PA ambient model, exponential length enlargement
-- realizes any externally specified downwards, multiplicatively closed cut
-- exactly as the new length cut's complete unary-power spectrum.
theorem exact_power_spectrum3349(I:A.α→Prop)
    (h1:I (oneA A))(hdown:Down3349 A I)
    (hm:∀ x y,I x→I y→I (A.mul x y))(k:A.α):
    TotalPower3349 A P (ExpCut3349 A P I) k ↔ I k := by
  constructor
  · intro h
    have h2:ExpCut3349 A P I (twoA A) :=
      ⟨oneA A,h1,by rw [power_one];exact le_refl A C _⟩
    obtain ⟨t,⟨b,hb,ht⟩,hpow⟩:=h (twoA A) h2
    exact hdown k b (two_power_reflect3349 A P k b (le_trans A C _ _ _ hpow ht)) hb
  · intro hk
    rintro x ⟨b,hb,hx⟩
    refine ⟨pw (twoA A) (A.mul b k),⟨A.mul b k,hm b k hb hk,le_refl A C _⟩,?_⟩
    rw [powerCompose3321 A P b k (twoA A)]
    exact powerBaseMono3321 A P _ _ k hx

-- The logical gluing theorem does not prove either historical compiler
-- interface; the model-specific receipts and cap compiler must supply them.
-- This endpoint makes exact what follows once the two implications hold.
theorem gap_exact3349(J:A.α→Prop)(Good:A.α→Prop)(D:Prop)
    (hnot:¬D)(hsome:∃ d,Good d)
    (hReceipt:∀ d k,Good d→¬Good k→TotalPower3349 A P J k)
    (hCompile:∀ k,Good k→TotalPower3349 A P J k→D)(k:A.α):
    (¬Good k) ↔ TotalPower3349 A P J k := by
  constructor
  · intro hb
    obtain ⟨d,hd⟩:=hsome
    exact hReceipt d k hd hb
  · intro hp hg
    exact hnot (hCompile k hg hp)

theorem bad_mul3349(J:A.α→Prop)(Good:A.α→Prop)(D:Prop)
    (hnot:¬D)(hsome:∃ d,Good d)
    (hReceipt:∀ d k,Good d→¬Good k→TotalPower3349 A P J k)
    (hCompile:∀ k,Good k→TotalPower3349 A P J k→D)(k l:A.α)
    (hk:¬Good k)(hl:¬Good l):¬Good (A.mul k l) := by
  apply (gap_exact3349 A P J Good D hnot hsome hReceipt hCompile _).mpr
  exact power_cut_mul3349 A P J k l
    ((gap_exact3349 A P J Good D hnot hsome hReceipt hCompile _).mp hk)
    ((gap_exact3349 A P J Good D hnot hsome hReceipt hCompile _).mp hl)

#print axioms gap_exact3349
#print axioms bad_mul3349
#print axioms two_power_pos3349
#print axioms two_power_strict3349
#print axioms two_power_reflect3349
#print axioms power_cut_mul3349
#print axioms power_cut_add3349
#print axioms power_cut_zero3349
#print axioms power_cut_succ3349
#print axioms power_cut_down3349
#print axioms exp_cut_down3349
#print axioms exp_cut_mul3349
#print axioms exact_power_spectrum3349
end ATG.PAResearch.R3349
