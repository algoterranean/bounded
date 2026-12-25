import PaperIVSeries1080Reference

namespace ATG.PaperIVSeries1081
open ATG.PaperIVSeries1080 ATG.PaperIVSeries1079 ATG.PaperIVSeries1078 ATG.PaperIVSeries1077
open ATG.TwoSorted PaperI.NativeFormula
set_option maxHeartbeats 2000000

/-- The alternative sequential capped-power table computes the same
finite clipped value as the binary checker. -/
theorem clipped_ten_step (C k : Nat) :
    min C (10*min C (10^k))=min C (10^(k+1)) := by
  rw [pow_succ']
  by_cases h : 10^k≤C
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega : C≤10^k)]
    have h1 : C≤10*C := by omega
    have h2 : C≤10*10^k := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
    rw [min_eq_left h1,min_eq_left h2]

/-- All supplied one-hot fields can be recovered at their bounded indices.
The chosen field value is unique, with no arithmetic oracle. -/
theorem read_fields (n t b : Nat) (w : List Bool) (h : RefLocal n t b w) :
    ∃ V : Nat→Nat→Nat,
      (∀ i tag,V i tag≤B n) ∧
      ∀ i≤t,∀ tag≤B n+4,∀ u≤B n,read n i tag u w↔u=V i tag := by
  classical
  obtain ⟨_,_,_,_,_,_,hot,_⟩ := h
  have hex : ∀ i tag, ∃ v, v≤B n ∧
       (i≤t→tag≤B n+4→∀ u≤B n,read n i tag u w↔u=v) := by
    intro i tag
    by_cases hi : i≤t
    · by_cases ht : tag≤B n+4
      · obtain ⟨v,hv,hr⟩ := hot i hi tag ht
        exact ⟨v,hv,fun _ _=>hr⟩
      · exact ⟨0,Nat.zero_le _,fun _ h=>False.elim (ht h)⟩
    · exact ⟨0,Nat.zero_le _,fun h=>False.elim (hi h)⟩
  choose V hv hr using hex
  exact ⟨V,hv,fun i hi tag ht=>hr i tag hi ht⟩

/-- Arbitrary locally accepted unary rectangular reference witnesses
yield the actual executable ultra-Liouville checker bit, not just a
syntactically plausible output. -/
theorem ref_local_sound (n t b : Nat) (w : List Bool) (h : RefLocal n t b w) :
    b=checkerBit n := by
  classical
  obtain ⟨V,hV,hread⟩ := read_fields n t b w h
  obtain ⟨_,_,_,hb,hp0,hq0,_,H⟩ := h
  have baseB : 10≤B n := by unfold B capBound pairBound; nlinarith
  have RV (i tag : Nat) (hi:i≤t) (ht:tag≤B n+4) :
      read n i tag (V i tag) w :=
    (hread i hi tag ht _ (hV _ _)).mpr rfl
  have ST (i : Nat) (hi:i≤t) := H i hi (V i 0) (hV _ _) (V i 1) (hV _ _)
    (V i 2) (hV _ _) (V i 3) (hV _ _)
    (RV i 0 hi (by omega)) (RV i 1 hi (by omega))
    (RV i 2 hi (by omega)) (RV i 3 hi (by omega))
  have POW (i : Nat) (hi:i≤t) :
      ∀ k≤B n,V i (4+k)=min (cap n (V i 1)) (10^k) := by
    intro k hk
    induction k with
    | zero =>
      have h0 := (hread i hi 4 (by omega) 1 (by omega)).mp (ST i hi).2.2.2.1
      have hc : 1≤cap n (V i 1) := by unfold cap; omega
      rw [pow_zero,min_eq_right hc]
      exact h0.symm
    | succ k ih =>
      have hr := (ST i hi).2.2.2.2.2.2.1 k (by omega)
        (V i (4+k)) (hV _ _) (V i (4+(k+1))) (hV _ _)
        (RV i (4+k) hi (by omega)) (RV i (4+(k+1)) hi (by omega))
      rw [hr,ih (by omega),clipped_ten_step]
  have inner (i : Nat) (hi:i≤t) :
      V i 2=min (cap n (V i 1)) (10^(V i 1)) := by
    have hq := hV i 1
    have hx := (hread i hi (4+V i 1) (by omega) (V i 2) (hV _ _)).mp (ST i hi).2.2.2.2.1
    rw [hx,POW i hi _ hq]
  have outer (i : Nat) (hi:i≤t) :
      V i 3=min (cap n (V i 1)) (10^(10^(V i 1))) := by
    have hx := hV i 2
    have hy := (hread i hi (4+V i 2) (by omega) (V i 3) (hV _ _)).mp (ST i hi).2.2.2.2.2.1
    rw [hy,POW i hi _ hx,inner i hi]
    exact (capPow_exact _ 10 _).symm.trans (capPow_decimal_exp_cap _ _)
  have STages : ∀ i≤t,V i 0=ultraNum i ∧ V i 1=ultraDen i := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨?_,?_⟩
      · have hh := (hread 0 hi 0 (by omega) 1 (by omega)).mp hp0
        exact hh.symm
      · have hh := (hread 0 hi 1 (by omega) 10 baseB).mp hq0
        exact hh.symm
    | succ i ih =>
      obtain ⟨hip,hiq⟩ := ih (by omega)
      have hi' : i≤t := by omega
      have Hfail := (ST i hi').2.2.2.2.2.2.2.1 (by omega)
      obtain ⟨hfail,hnextq,r,hrBound,hr,hrb,hnextp⟩ := Hfail
      have ho := outer i hi'
      rw [hiq] at ho hfail
      have hout : V i 3=ultraDen (i+1) := by
        change V i 3=min (cap n (ultraDen i)) (ultraDen (i+1)) at ho
        rw [ho] at hfail
        have hle : ultraDen (i+1)≤cap n (ultraDen i) := by
          by_contra hh; have hh' : cap n (ultraDen i)≤ultraDen (i+1) := by omega
          rw [min_eq_left hh'] at hfail; omega
        rw [ho,min_eq_right hle]
      have nq := (hread (i+1) hi 1 (by omega) (V i 3) (hV _ _)).mp hnextq
      have np := (hread (i+1) hi 0 (by omega) (V i 0*r+1) hrb).mp hnextp
      have hdiv : ultraDen (i+1)/ultraDen i = r := by
        rw [←hout,←hr,hiq,Nat.mul_div_cancel_left _ (ultra_den_pos i)]
      have hk : r=10^(ultraExp (i+1)-ultraExp i) := by
        rw [ultra_den_step,Nat.mul_div_cancel_left _ (ultra_den_pos i)] at hdiv
        exact hdiv.symm
      exact ⟨by rw [←np,hip,hk];rfl,nq.symm.trans hout⟩
  obtain ⟨hp,hq⟩ := STages t (le_refl t)
  obtain ⟨hpass,v,hv,u,hu,hv1,hv2,huBounds,hvb⟩ := (ST t (le_refl t)).2.2.2.2.2.2.2.2 rfl
  rw [outer t (le_refl t),hq] at hpass
  have hlt : 2*(n+1)*ultraDen t < 10^(10^ultraDen t) := by
    have he : cap n (ultraDen t)≤10^(10^ultraDen t) := by
      rw [←hpass]; exact min_le_right _ _
    unfold cap at he
    omega
  have pass := (ultraExceeds_exact _ _).mpr hlt
  have out := stage_pass_schedule n t ((stage_pass_exact n _ _).mpr pass)
  have haV : ((n+1)*V t 0)/V t 1=v := by
    exact Nat.div_eq_of_lt_le (by simpa [mul_comm] using hv1) (by simpa [mul_comm] using hv2)
  have haU : (n*V t 0)/V t 1=u := by
    exact Nat.div_eq_of_lt_le (by simpa [mul_comm] using huBounds.1) (by simpa [mul_comm] using huBounds.2)
  rw [hp,hq] at haV haU
  rw [ratWord,haV,haU] at out
  rw [(checker_correct n).2,←out]
  omega

theorem reference_literal_sound (n t b : Nat) (w : List Bool)
    (h : Eval listModel (ATG.PaperIVSeries1080.numEnv n t b) (fun _=>w) referenceFormula) :
    b=checkerBit n :=
  ref_local_sound n t b w ((reference_formula_exact _ _ _ _).mp h)

end ATG.PaperIVSeries1081
