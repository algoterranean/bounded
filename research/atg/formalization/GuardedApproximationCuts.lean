import GuardedParetoApproximation

set_option maxHeartbeats 500000

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

theorem lower_fraction_iff {a d b e : Nat} (hd : 0<d) (he : 0<e) :
    a*e<b*d ↔ rate a d<rate b e := (rate_lt_iff hd he).symm

theorem complement_fraction_iff {a d b e k : Nat} (hd : 0<d) (he : 0<e) :
    (a*e+b*d)*(k+1)<k*d*e ↔ rate a d+rate b e<(k:ℝ)/(k+1) := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he' : (0:ℝ)<e := by exact_mod_cast he
  have hk' : (0:ℝ)<(k:ℝ)+1 := by positivity
  unfold rate
  rw [div_add_div _ _ hd'.ne' he'.ne',div_lt_div_iff₀ (mul_pos hd' he') hk']
  exact_mod_cast (show (a*e+b*d)*(k+1)<k*d*e ↔ (a*e+d*b)*(k+1)<k*(d*e) by rw [Nat.mul_assoc k d e,Nat.mul_comm d b])

/-- Lower-cut semidecision test for a candidate rational approximation. -/
def approxLowerTest (ad be : Nat×Nat) : Option Nat :=
  if ad.1*be.2<be.1*ad.2 then some 0 else none

/-- Complementary-cut semidecision test uses the certified error radius
    1/(k+1), not just the lower approximation alone. -/
def approxUpperTest (ad be : Nat×Nat) (k : Nat) : Option Nat :=
  if (ad.1*be.2+be.1*ad.2)*(k+1)<k*ad.2*be.2 then some 0 else none

theorem approxLowerTest_prim : Primrec₂ approxLowerTest := by
  have ha : Primrec (fun x : (Nat×Nat)×(Nat×Nat)=>x.1.1) := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun x : (Nat×Nat)×(Nat×Nat)=>x.1.2) := Primrec.snd.comp Primrec.fst
  have hb : Primrec (fun x : (Nat×Nat)×(Nat×Nat)=>x.2.1) := Primrec.fst.comp Primrec.snd
  have he : Primrec (fun x : (Nat×Nat)×(Nat×Nat)=>x.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_mul.comp ha he) (Primrec.nat_mul.comp hb hd))
    (Primrec.const _) (Primrec.const _)

theorem approxUpperTest_prim :
    Primrec (fun z : ((Nat×Nat)×(Nat×Nat))×Nat=>approxUpperTest z.1.1 z.1.2 z.2) := by
  let U := ((Nat×Nat)×(Nat×Nat))×Nat
  have ha : Primrec (fun x : U=>x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec (fun x : U=>x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun x : U=>x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have he : Primrec (fun x : U=>x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hk : Primrec (fun x : U=>x.2) := Primrec.snd
  have hl := Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp ha he)
    (Primrec.nat_mul.comp hb hd)) (Primrec.succ.comp hk)
  have hr := Primrec.nat_mul.comp (Primrec.nat_mul.comp hk hd) he
  exact Primrec.ite (Primrec.nat_lt.comp hl hr) (Primrec.const _) (Primrec.const _)

theorem approxUpper_dom {x : ℝ} (f : Nat→Nat×Nat)
    (h : ∀ k,0<(f k).1 ∧ (f k).1<(f k).2 ∧ rate (f k).1 (f k).2<x ∧
      x-rate (f k).1 (f k).2<1/((k:ℝ)+1)) (a d : Nat) (ha : 0<a) (had : a<d) :
    (Nat.rfindOpt (fun k=>approxUpperTest (a,d) (f k) k)).Dom ↔ rate a d<1-x := by
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨k,w,hw⟩
    obtain ⟨hb,hbe,hlo,herr⟩ := h k
    unfold approxUpperTest at hw
    split at hw
    · rename_i hlt
      have hh := (complement_fraction_iff (ha.trans had) (hb.trans hbe)).mp hlt
      have heq : (k:ℝ)/(k+1)+1/(k+1)=1 := by field_simp
      linarith
    · simp at hw
  · intro hr
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0<1-x-rate a d by linarith)
    obtain ⟨hb,hbe,hlo,herr⟩ := h k
    have heq : (k:ℝ)/(k+1)+1/(k+1)=1 := by field_simp
    have hlt : rate a d+rate (f k).1 (f k).2<(k:ℝ)/(k+1) := by linarith
    have hnum := (complement_fraction_iff (a:=a) (b:=(f k).1) (ha.trans had) (hb.trans hbe)).mpr hlt
    refine ⟨k,0,?_⟩
    unfold approxUpperTest
    rw [if_pos hnum]
    rfl

theorem approxLower_dom {x : ℝ} (f : Nat→Nat×Nat)
    (h : ∀ k,0<(f k).1 ∧ (f k).1<(f k).2 ∧ rate (f k).1 (f k).2<x ∧
      x-rate (f k).1 (f k).2<1/((k:ℝ)+1)) (a d : Nat) (ha : 0<a) (had : a<d) :
    (Nat.rfindOpt (fun k=>approxLowerTest (a,d) (f k))).Dom ↔ rate a d<x := by
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨k,w,hw⟩
    obtain ⟨hb,hbe,hlo,herr⟩ := h k
    unfold approxLowerTest at hw
    split at hw
    · rename_i hlt
      exact ((lower_fraction_iff (ha.trans had) (hb.trans hbe)).mp hlt).trans hlo
    · simp at hw
  · intro hr
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0<x-rate a d by linarith)
    obtain ⟨hb,hbe,hlo,herr⟩ := h k
    have hlt : rate a d<rate (f k).1 (f k).2 := by linarith
    refine ⟨k,0,?_⟩
    unfold approxLowerTest
    rw [if_pos ((lower_fraction_iff (ha.trans had) (hb.trans hbe)).mpr hlt)]
    rfl

#print axioms lower_fraction_iff
#print axioms complement_fraction_iff
#print axioms approxLowerTest_prim
#print axioms approxUpperTest_prim
#print axioms approxLower_dom
#print axioms approxUpper_dom
end
end ATG.GuardedResourcePrograms
