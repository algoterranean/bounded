import EncodingCount

namespace ATG.LatticeIncidence
open ATG.EncodingCount

/-- Scalar affine form on signed allocation coordinates. -/
def form (z a b i j : Int) : Int := z+a*i+b*j

theorem form_difference (z a b i j i' j' : Int)
    (h : form z a b i j = form z a b i' j') :
    a*(i-i')+b*(j-j')=0 := by
  unfold form at h
  rw [Int.mul_sub,Int.mul_sub]
  omega

/-- Adjugate identities over signed integers, proved by explicit
distributivity and commutativity, not assumed as rank hypotheses. -/
theorem adjugate_first (a b c d x y : Int) :
    (a*d-b*c)*x = d*(a*x+b*y)-b*(c*x+d*y) := by
  calc
    (a*d-b*c)*x = a*d*x-b*c*x := Int.sub_mul _ _ _
    _ = d*(a*x)-b*(c*x) := by ac_rfl
    _ = (d*(a*x)+d*(b*y))-(b*(c*x)+b*(d*y)) := by
      have h : d*(b*y)=b*(d*y) := by ac_rfl
      omega
    _ = _ := by rw [Int.mul_add,Int.mul_add]

theorem adjugate_second (a b c d x y : Int) :
    (a*d-b*c)*y = a*(c*x+d*y)-c*(a*x+b*y) := by
  calc
    (a*d-b*c)*y = a*d*y-b*c*y := Int.sub_mul _ _ _
    _ = a*(d*y)-c*(b*y) := by ac_rfl
    _ = (a*(c*x)+a*(d*y))-(c*(a*x)+c*(b*y)) := by
      have h : a*(c*x)=c*(a*x) := by ac_rfl
      omega
    _ = _ := by rw [Int.mul_add,Int.mul_add]

/-- Nonzero terminal incidence determinant gives an injective pair of
signed affine forms, on all integer allocations, not merely a grid. -/
theorem determinant_injective (h0 e0 a b c d i j i' j' : Int)
    (det : a*d-b*c≠0)
    (h1 : form h0 a b i j=form h0 a b i' j')
    (h2 : form e0 c d i j=form e0 c d i' j') :
    i=i' ∧ j=j' := by
  have hx := form_difference _ _ _ _ _ _ _ h1
  have hy := form_difference _ _ _ _ _ _ _ h2
  have hfirst := adjugate_first a b c d (i-i') (j-j')
  have hsecond := adjugate_second a b c d (i-i') (j-j')
  rw [hx,hy,Int.mul_zero,Int.mul_zero,Int.sub_self] at hfirst hsecond
  have hi := (Int.mul_eq_zero.mp hfirst).resolve_left det
  have hj := (Int.mul_eq_zero.mp hsecond).resolve_left det
  exact ⟨Int.eq_of_sub_eq_zero hi,Int.eq_of_sub_eq_zero hj⟩

/-- One-dimensional signed coefficient extrema on a bounded interval. -/
theorem affine_one_dim (a x I : Int) (hx : 0≤x) (hxI : x≤I) :
    min 0 (a*I) ≤ a*x ∧ a*x ≤ max 0 (a*I) := by
  by_cases ha : 0≤a
  · have hzero := Int.mul_nonneg ha hx
    have hbound := Int.mul_le_mul_of_nonneg_left hxI ha
    have hI : 0≤a*I := Int.le_trans hzero hbound
    exact ⟨by simpa [Int.min_eq_left hI] using hzero,
      by simpa [Int.max_eq_right hI] using hbound⟩
  · have ha' : a≤0 := by omega
    have hzero : a*x≤0 := by
      have h := Int.mul_le_mul_of_nonpos_left ha' hx
      simpa using h
    have hbound := Int.mul_le_mul_of_nonpos_left ha' hxI
    have hI : a*I≤0 := Int.le_trans hbound hzero
    exact ⟨by simpa [Int.min_eq_right hI] using hbound,
      by simpa [Int.max_eq_left hI] using hzero⟩

/-- Checking all four corners suffices for an affine upper bound
throughout the rectangular allocation domain. -/
theorem corners_upper (z a b I J cap i j : Int)
    (hi : 0≤i) (hI : i≤I) (hj : 0≤j) (hJ : j≤J)
    (h00 : form z a b 0 0≤cap) (hI0 : form z a b I 0≤cap)
    (h0J : form z a b 0 J≤cap) (hIJ : form z a b I J≤cap) :
    form z a b i j≤cap := by
  have h1 := (affine_one_dim a i I hi hI).2
  have h2 := (affine_one_dim b j J hj hJ).2
  unfold form at *
  by_cases ha : 0≤a*I
  · rw [Int.max_eq_right ha] at h1
    by_cases hb : 0≤b*J
    · rw [Int.max_eq_right hb] at h2
      omega
    · rw [Int.max_eq_left (show b*J≤0 by omega)] at h2
      simp at hI0
      omega
  · rw [Int.max_eq_left (show a*I≤0 by omega)] at h1
    by_cases hb : 0≤b*J
    · rw [Int.max_eq_right hb] at h2
      simp at h0J
      omega
    · rw [Int.max_eq_left (show b*J≤0 by omega)] at h2
      simp at h00
      omega

/-- The companion lower corner test certifies all nonnegative
copy-number coordinates (or other affine lower guards). -/
theorem corners_lower (z a b I J cap i j : Int)
    (hi : 0≤i) (hI : i≤I) (hj : 0≤j) (hJ : j≤J)
    (h00 : cap≤form z a b 0 0) (hI0 : cap≤form z a b I 0)
    (h0J : cap≤form z a b 0 J) (hIJ : cap≤form z a b I J) :
    cap≤form z a b i j := by
  have h1 := (affine_one_dim a i I hi hI).1
  have h2 := (affine_one_dim b j J hj hJ).1
  unfold form at *
  by_cases ha : 0≤a*I
  · rw [Int.min_eq_left ha] at h1
    by_cases hb : 0≤b*J
    · rw [Int.min_eq_left hb] at h2
      simp at h00
      omega
    · rw [Int.min_eq_right (show b*J≤0 by omega)] at h2
      simp at h0J
      omega
  · rw [Int.min_eq_right (show a*I≤0 by omega)] at h1
    by_cases hb : 0≤b*J
    · rw [Int.min_eq_left hb] at h2
      simp at hI0
      omega
    · rw [Int.min_eq_right (show b*J≤0 by omega)] at h2
      omega

abbrev GridPoint (I J : Nat) := Fin (I+1) × Fin (J+1)

def grid (I J : Nat) : List (GridPoint I J) :=
  (List.finRange ((I+1)*(J+1))).map unpack

theorem grid_length (I J : Nat) : (grid I J).length=(I+1)*(J+1) := by
  simp [grid]

theorem grid_nodup (I J : Nat) : (grid I J).Nodup := by
  apply nodup_map_of_inj unpack _ (finRange_nodup _)
  intro a b he
  have h := congrArg pack he
  simpa only [pack_unpack] using h

theorem grid_complete (I J : Nat) (p : GridPoint I J) : p∈grid I J := by
  exact List.mem_map.mpr ⟨pack p,List.mem_finRange _,unpack_pack p⟩

def outputAt {I J : Nat} (z c d : Int) (p : GridPoint I J) : Int :=
  form z c d (Int.ofNat p.1.val) (Int.ofNat p.2.val)

def terminalAt {I J : Nat} (h0 e0 a b c d : Int) (p : GridPoint I J) :
    Int×Int := (outputAt h0 a b p,outputAt e0 c d p)

theorem terminal_injective {I J : Nat} (h0 e0 a b c d : Int)
    (det : a*d-b*c≠0) (p q : GridPoint I J)
    (he : terminalAt h0 e0 a b c d p=terminalAt h0 e0 a b c d q) :
    p=q := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  have h := determinant_injective h0 e0 a b c d _ _ _ _ det h1 h2
  exact Prod.ext (Fin.ext (Int.ofNat_inj.mp h.1)) (Fin.ext (Int.ofNat_inj.mp h.2))

/-- A supplied deterministic terminal pair tied to the same word
turns incidence injectivity into actual word distinctness. -/
theorem word_injective {I J : Nat} {Word : Type} (word : GridPoint I J→Word)
    (h0 e0 a b c d : Int) (det : a*d-b*c≠0)
    (deterministic : ∀ p q, word p=word q →
      terminalAt h0 e0 a b c d p=terminalAt h0 e0 a b c d q)
    (p q : GridPoint I J) (he : word p=word q) : p=q :=
  terminal_injective h0 e0 a b c d det p q (deterministic p q he)

/-- Local restricted map injection gives a duplicate-free image. -/
theorem restricted_map_nodup {A B : Type} (xs : List A) (f : A→B)
    (nd : xs.Nodup)
    (inj : ∀ a, a∈xs → ∀ b, b∈xs → f a=f b → a=b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hna,ht⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨b,hb,hfb⟩ := List.mem_map.mp h
      have he := inj b (List.mem_cons_of_mem a hb) a (by simp) hfb
      exact hna (he ▸ hb)
    · exact ih ht (fun a ha b hb he =>
        inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) he)

def matchPoints (I J : Nat) (z c d target : Int) : List (GridPoint I J) :=
  (grid I J).filter (fun p => decide (outputAt z c d p=target))

def misses (I J : Nat) (z c d target : Int) : List (GridPoint I J) :=
  (grid I J).filter (fun p => !(decide (outputAt z c d p=target)))

theorem matches_mem {I J : Nat} {z c d target : Int} {p : GridPoint I J}
    (h : p∈matchPoints I J z c d target) : outputAt z c d p=target := by
  exact of_decide_eq_true (List.mem_filter.mp h).2

/-- Nonzero second slope: each first-coordinate row admits at most one
length match, by exact integer cancellation. -/
theorem match_count_rows (I J : Nat) (z c d target : Int) (hd : d≠0) :
    (matchPoints I J z c d target).length≤I+1 := by
  let ms := matchPoints I J z c d target
  have hnd : ms.Nodup := (grid_nodup I J).sublist List.filter_sublist
  have hr : (ms.map Prod.fst).Nodup := restricted_map_nodup ms Prod.fst hnd
    (fun p hp q hq he => by
      have hx := matches_mem hp
      have hy := matches_mem hq
      have hh : outputAt z c d p=outputAt z c d q := hx.trans hy.symm
      have he' : Int.ofNat p.1.val = Int.ofNat q.1.val := congrArg (fun f : Fin (I+1) => Int.ofNat f.val) he
      unfold outputAt form at hh
      rw [he'] at hh
      have hdprod : d*(Int.ofNat p.2.val-Int.ofNat q.2.val)=0 := by
        rw [Int.mul_sub]
        omega
      have hj := Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hdprod).resolve_left hd)
      exact Prod.ext he (Fin.ext (Int.ofNat_inj.mp hj)))
  have hle := length_le_subset (ms.map Prod.fst) (List.finRange (I+1)) hr
    (fun a _ => List.mem_finRange a)
  simpa [ms] using hle

/-- Nonzero first slope: each second-coordinate column admits at most
one length match. -/
theorem match_count_cols (I J : Nat) (z c d target : Int) (hc : c≠0) :
    (matchPoints I J z c d target).length≤J+1 := by
  let ms := matchPoints I J z c d target
  have hnd : ms.Nodup := (grid_nodup I J).sublist List.filter_sublist
  have hr : (ms.map Prod.snd).Nodup := restricted_map_nodup ms Prod.snd hnd
    (fun p hp q hq he => by
      have hx := matches_mem hp
      have hy := matches_mem hq
      have hh : outputAt z c d p=outputAt z c d q := hx.trans hy.symm
      have he' : Int.ofNat p.2.val=Int.ofNat q.2.val := congrArg (fun f : Fin (J+1) => Int.ofNat f.val) he
      unfold outputAt form at hh
      rw [he'] at hh
      have hcprod : c*(Int.ofNat p.1.val-Int.ofNat q.1.val)=0 := by
        rw [Int.mul_sub]
        omega
      have hi := Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hcprod).resolve_left hc)
      exact Prod.ext (Fin.ext (Int.ofNat_inj.mp hi)) he)
  have hle := length_le_subset (ms.map Prod.snd) (List.finRange (J+1)) hr
    (fun a _ => List.mem_finRange a)
  simpa [ms] using hle

theorem filter_partition {A : Type} (p : A→Bool) (xs : List A) :
    (xs.filter p).length+(xs.filter (fun a => !(p a))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [List.filter,h] <;> omega

/-- Exact finite G423 bound: nonzero head/output determinant ensures
at most one affine length-match line, and at least the stated many
distinct wrong-length points. -/
theorem mismatch_grid_bound (I J : Nat) (z a b c d target : Int)
    (det : a*d-b*c≠0) :
    (I+1)*(J+1)≤(misses I J z c d target).length+max (I+1) (J+1) := by
  have hmatch : (matchPoints I J z c d target).length≤max (I+1) (J+1) := by
    by_cases hd : d=0
    · have hc : c≠0 := by intro hc; apply det; simp [hd,hc]
      exact Nat.le_trans (match_count_cols I J z c d target hc) (Nat.le_max_right _ _)
    · exact Nat.le_trans (match_count_rows I J z c d target hd) (Nat.le_max_left _ _)
  have hp := filter_partition (fun p : GridPoint I J => decide (outputAt z c d p=target)) (grid I J)
  change (matchPoints I J z c d target).length+(misses I J z c d target).length=(grid I J).length at hp
  rw [grid_length] at hp
  omega

/-- The wrong-length grid points yield that many distinct translated
words, when equal words entail equal actual terminal pairs. Positivity,
checked replay and native success conditions are separate obligations. -/
theorem distinct_miss_words {Word : Type} (I J : Nat)
    (word : GridPoint I J→Word) (h0 e0 a b c d target : Int)
    (det : a*d-b*c≠0)
    (deterministic : ∀ p q, word p=word q →
      terminalAt h0 e0 a b c d p=terminalAt h0 e0 a b c d q) :
    let ws := (misses I J e0 c d target).map word
    ws.Nodup ∧ (I+1)*(J+1)≤ws.length+max (I+1) (J+1) ∧
      (∀ w, w∈ws → ∃ p : GridPoint I J, word p=w ∧ outputAt e0 c d p≠target) := by
  dsimp
  have nd : (misses I J e0 c d target).Nodup :=
    (grid_nodup I J).sublist List.filter_sublist
  refine ⟨nodup_map_of_inj word (word_injective word h0 e0 a b c d det deterministic) nd, ?_, ?_⟩
  · rw [List.length_map]
    exact mismatch_grid_bound I J e0 a b c d target det
  · intro w hw
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hw
    refine ⟨p,he,?_⟩
    have hp' := (List.mem_filter.mp hp).2
    intro hm
    rw [hm] at hp'
    simp at hp'

end ATG.LatticeIncidence
#print axioms ATG.LatticeIncidence.distinct_miss_words
#print axioms ATG.LatticeIncidence.determinant_injective
#print axioms ATG.LatticeIncidence.corners_upper
#print axioms ATG.LatticeIncidence.corners_lower
#print axioms ATG.LatticeIncidence.mismatch_grid_bound
