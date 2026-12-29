import PaperI

namespace ROOT2151
open PaperI
open PaperI.Native

theorem cap_le (a B d : Nat) (hB : 1 ≤ B) : capped a B d ≤ B := by
  cases d with
  | zero => exact hB
  | succ d => exact Nat.min_le_left _ _

theorem cap_pos (a B d : Nat) (ha : 1 ≤ a) (hB : 1 ≤ B) :
    1 ≤ capped a B d := by
  induction d with
  | zero => simp [capped]
  | succ d ih =>
    change 1 ≤ min B (a * capped a B d)
    have h := Nat.mul_le_mul ha ih
    simp only [Nat.one_mul] at h
    omega

theorem cap_step_mono (a B d : Nat) (ha : 1 ≤ a) (hB : 1 ≤ B) :
    capped a B d ≤ capped a B (d+1) := by
  have h := Nat.mul_le_mul_right (capped a B d) ha
  simp only [Nat.one_mul] at h
  change capped a B d ≤ min B (a*capped a B d)
  have hf := cap_le a B d hB
  omega

theorem cap_degree_mono (a B d e : Nat) (ha : 1 ≤ a) (hB : 1 ≤ B)
    (hde : d ≤ e) : capped a B d ≤ capped a B e := by
  induction e with
  | zero =>
    have h : d = 0 := by omega
    subst d
    exact Nat.le_refl _
  | succ e ih =>
    by_cases h : d = e+1
    · subst d; apply Nat.le_refl
    · have he : d≤e := by omega
      exact Nat.le_trans (ih he) (cap_step_mono a B e ha hB)

theorem cap_base_mono (a b B d : Nat) (hab : a ≤ b) :
    capped a B d ≤ capped b B d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have h := Nat.mul_le_mul hab ih
    change min B (a*capped a B d) ≤ min B (b*capped b B d)
    omega

theorem cap_mul_compat (B x y : Nat) (hB : 1≤B) :
    min B (min B x * min B y) = min B (x*y) := by
  by_cases hx : x=0
  · subst x; simp
  by_cases hy : y=0
  · subst y; simp
  have hx' : 1≤x := by omega
  have hy' : 1≤min B y := by omega
  calc
    min B (min B x * min B y) = min B (min B y * min B x) := by rw [Nat.mul_comm (min B x)]
    _ = min B (min B y * x) := min_mul_cap _ _ _ hy'
    _ = min B (x * min B y) := by rw [Nat.mul_comm (min B y)]
    _ = min B (x*y) := min_mul_cap _ _ _ hx'

theorem cap_add_degree (a B j k : Nat) (ha : 1≤a) (hB : 1≤B) :
    capped a B (j+k) = min B (capped a B j * capped a B k) := by
  induction k with
  | zero =>
    simp [capped, Nat.min_eq_right (cap_le a B j hB)]
  | succ k ih =>
    change min B (a*capped a B (j+k)) =
      min B (capped a B j * min B (a*capped a B k))
    rw [ih, min_mul_cap a B _ ha,
      min_mul_cap (capped a B j) B _ (cap_pos a B j ha hB)]
    simp [Nat.mul_left_comm]

theorem cap_nested (a B T d : Nat) (ha : 1≤a) (hT : 1≤T) (hTB : T≤B) :
    min T (capped a B d) = capped a T d := by
  induction d with
  | zero => simp [capped,Nat.min_eq_right hT]
  | succ d ih =>
    change min T (min B (a*capped a B d)) = min T (a*capped a T d)
    rw [← Nat.min_assoc, Nat.min_eq_left hTB, ← min_mul_cap a T _ ha, ih]

theorem cap_growth (a B d : Nat) (ha : 2≤a) (hB : 1≤B) :
    min B (d+1) ≤ capped a B d := by
  induction d with
  | zero => simp [capped,Nat.min_eq_right hB]
  | succ d ih =>
    have hpos : 1≤capped a B d := cap_pos a B d (by omega) hB
    have hle := cap_le a B d hB
    change min B (d+2) ≤ min B (a*capped a B d)
    have hm := Nat.mul_le_mul_right (capped a B d) ha
    omega

theorem cap_compose (a B j x : Nat) (ha : 1≤a) (hB : 1≤B)
    (hx : min B x ≤ capped a B j) (c : Nat) :
    capped x B c ≤ capped a B (j*c) := by
  induction c with
  | zero => simp [capped]
  | succ c ih =>
    change min B (x*capped x B c) ≤ capped a B (j*(c+1))
    rw [Nat.mul_succ,cap_add_degree a B _ _ ha hB]
    have hl := cap_le x B c hB
    have hcap : min B (x*capped x B c) =
        min B (min B x*capped x B c) := by
      rw [← cap_mul_compat B x (capped x B c) hB, Nat.min_eq_right hl]
    rw [hcap]
    have hmul := Nat.mul_le_mul hx ih
    rw [Nat.mul_comm (capped a B (j*c))]
    omega

theorem cap_host_sum (a B T d L : Nat) (ha : 2≤a) (hB : 1≤B)
    (hd : 1≤d) (hL : 1≤L) (hT : T≤capped a B d) :
    min B (T+(a-2)+L) ≤ capped a B (d+L+2) := by
  let q := capped a B (d+L)
  have hq : q≤B := cap_le a B _ hB
  have ht : T≤q := Nat.le_trans hT (cap_degree_mono a B d (d+L) (by omega) hB (by omega))
  have hn : min B a ≤ q := by
    have hm := cap_degree_mono a B 1 (d+L) (by omega) hB (by omega)
    simpa [capped] using hm
  have hl : min B L ≤ q := by
    have g := cap_growth a B L ha hB
    have m := cap_degree_mono a B L (d+L) (by omega) hB (by omega)
    omega
  have hsum : min B (T+(a-2)+L) ≤ min B (q*3) := by
    omega
  have h3 : min B 3 ≤ capped a B 2 := by
    change min B 3 ≤ min B (a*min B (a*1))
    rw [Nat.mul_one,min_mul_cap a B a (by omega)]
    have h4 := Nat.mul_le_mul ha ha
    omega
  have hm := Nat.mul_le_mul_left q h3
  have hc : min B (q*3) = min B (q*min B 3) := by
    rw [← cap_mul_compat B q 3 hB, Nat.min_eq_right hq]
  rw [cap_add_degree a B _ 2 (by omega) hB]
  change min B (T+(a-2)+L) ≤ min B (q*capped a B 2)
  exact Nat.le_trans hsum (by rw [hc]; omega)

theorem capped_wrapper_transfer (a B T S d L C : Nat)
    (ha : 2≤a) (hB : 1≤B) (hTB : T≤B) (hSB : S≤B)
    (ht : 1≤T) (hs : 1≤S) (hd : 1≤d) (hL : 1≤L)
    (hc : 1≤C) (target : capped a T d = T)
    (wrapper : S ≤ min B (C*capped (T+(a-2)+L) B C)) :
    capped a S (C*(d+L+3)) = S := by
  have hnest := cap_nested a B T d (by omega) ht hTB
  rw [target] at hnest
  have hTcap : T≤capped a B d := by omega
  have hsum := cap_host_sum a B T d L ha hB hd hL hTcap
  have hpow := cap_compose a B (d+L+2) (T+(a-2)+L) (by omega) hB hsum C
  have hcapped : min B C ≤ capped a B C := by
    have g := cap_growth a B C ha hB
    omega
  have hmul := Nat.mul_le_mul hcapped hpow
  have hcap : min B (C*capped (T+(a-2)+L) B C) =
      min B (min B C*capped (T+(a-2)+L) B C) := by
    rw [← cap_mul_compat B C (capped (T+(a-2)+L) B C) hB,
      Nat.min_eq_right (cap_le _ _ _ hB)]
  have e : C+(d+L+2)*C = C*(d+L+3) := by
    rw [show d+L+3 = (d+L+2)+1 by omega, Nat.mul_succ, Nat.mul_comm C (d+L+2)]
    omega
  have hbound : S≤capped a B (C*(d+L+3)) := by
    rw [hcap] at wrapper
    rw [← e,cap_add_degree a B C ((d+L+2)*C) (by omega) hB]
    omega
  rw [← cap_nested a B S (C*(d+L+3)) (by omega) hs hSB]
  exact Nat.min_eq_left hbound

/-- Actual accepted historical packet implies the capped endpoint without a power expression. -/
theorem actual_packed_cap {b T d : Nat} {w : Bits}
    (h : checkPackedClock b T d w=true) : capped b T d=T := by
  unfold checkPackedClock at h
  cases hp : unpackClock T d w with
  | none => simp [hp] at h
  | some W =>
    cases hv : decodeList (decodeHot (T+1)) W with
    | none => simp [hp,hv] at h
    | some vs =>
      have hcheck : checkClockVals b T d vs=true := by simpa [hp,hv] using h
      obtain ⟨_,h0,hstep,hend⟩ := (checkClockVals_exact b T d vs).mp hcheck
      have hh : ∀ i, i≤d → vs.getD i 0=capped b T i := by
        intro i
        induction i with
        | zero => intro _; exact h0
        | succ i ih =>
          intro hi
          have hs : vs.getD (i+1) 0 = min T (b*vs.getD i 0) := hstep i (by omega)
          rw [hs, capped, ih (by omega)]
      rw [← hh d (by omega)]
      exact hend

/-- Actual pack constructor using capped values only; output bits are historical one-hot rows. -/
def makePaidClock (b T d : Nat) : Bits :=
  packClock T d (((List.range (d+1)).map (capped b T)).map (oneHot (T+1)))

theorem makePaidClock_accept (b T d : Nat) (ht : 1≤T)
    (h : capped b T d=T) : checkPackedClock b T d (makePaidClock b T d)=true := by
  let vs := (List.range (d+1)).map (capped b T)
  let W := vs.map (oneHot (T+1))
  have hv : ∀ i, i≤d → vs.getD i 0=capped b T i := by
    intro i hi
    simp [vs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega : i<d+1)]
  have hg : (clockCodec T d).good W := by
    unfold clockCodec
    rw [listCodec_good]
    constructor
    · simp [W,vs]
    · intro w hw
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hw
      rw [← he]
      exact oneHot_length _ _
  have hd : decodeList (decodeHot (T+1)) W=some vs := by
    apply decodeList_map
    intro a ha
    obtain ⟨i,_,he⟩ := List.mem_map.mp ha
    have hm := cap_le b T i ht
    exact decodeHot_exact.mpr ⟨by omega,rfl⟩
  have hc : ClockCert b T d (fun i=>vs.getD i 0) := by
    constructor
    · change vs.getD 0 0=1
      rw [hv _ (by omega)]
      rfl
    constructor
    · intro i hi
      change vs.getD (i+1) 0=min T (b*vs.getD i 0)
      rw [hv _ (by omega),hv _ (by omega)]
      rfl
    · change vs.getD d 0=T
      rw [hv _ (by omega)]
      exact h
  have hu : unpackClock T d (packClock T d W)=some W := by
    simp [unpackClock,packClock,unmark_mark,((clockCodec T d).exact_decode _ _).mpr ⟨hg,rfl⟩]
  change checkPackedClock b T d (packClock T d W)=true
  simp [checkPackedClock,hu,hd,(checkClockVals_exact _ _ _ _).mpr ⟨by simp [vs],hc⟩]

theorem actual_packed_transfer (b a B T S d L C : Nat)
    (hb : b≤a) (ha : 2≤a) (hB : 1≤B) (hTB : T≤B) (hSB : S≤B)
    (ht : 1≤T) (hs : 1≤S) (hd : 1≤d) (hL : 1≤L)
    (hc : 1≤C) (w : Bits) (old : checkPackedClock b T d w=true)
    (wrapper : S ≤ min B (C*capped (T+(a-2)+L) B C)) :
    checkPackedClock a S (C*(d+L+3)) (makePaidClock a S (C*(d+L+3)))=true := by
  have h := actual_packed_cap old
  have hm := cap_base_mono b a T d hb
  have hnew : capped a T d=T := by
    have hl := cap_le a T d ht
    omega
  exact makePaidClock_accept _ _ _ hs
    (capped_wrapper_transfer a B T S d L C ha hB hTB hSB ht hs hd hL hc hnew wrapper)

theorem actual_new_packet_length (b T d : Nat) (ht : 1≤T) (h : capped b T d=T) :
    (makePaidClock b T d).length=(d+1)*(T+1)+1 :=
  packedClock_length (makePaidClock_accept b T d ht h)

/-- A fixed source-preprocessor and arbitrary represented target clock compose without
    promoting either internal exponent to an external standard one. -/
theorem cap_two_stage_sum (a B P T j d L : Nat) (ha : 2≤a) (hB : 1≤B)
    (hj : 1≤j) (hd : 1≤d) (hL : 1≤L)
    (hp : P≤capped a B j) (ht : T≤capped a B d) :
    min B (P+T+(a-2)+L) ≤ capped a B (j+d+L+2) := by
  let q := capped a B (j+d+L)
  have hq : q≤B := cap_le a B _ hB
  have hp' : P≤q := Nat.le_trans hp (cap_degree_mono a B j (j+d+L) (by omega) hB (by omega))
  have ht' : T≤q := Nat.le_trans ht (cap_degree_mono a B d (j+d+L) (by omega) hB (by omega))
  have hn : min B a ≤ q := by
    have hm := cap_degree_mono a B 1 (j+d+L) (by omega) hB (by omega)
    simpa [capped] using hm
  have hl : min B L≤q := by
    have g := cap_growth a B L ha hB
    have m := cap_degree_mono a B L (j+d+L) (by omega) hB (by omega)
    omega
  have hsum : min B (P+T+(a-2)+L) ≤ min B (q*4) := by omega
  have h4 : min B 4 ≤ capped a B 2 := by
    change min B 4 ≤ min B (a*min B (a*1))
    rw [Nat.mul_one,min_mul_cap a B a (by omega)]
    have h4 := Nat.mul_le_mul ha ha
    omega
  have hm := Nat.mul_le_mul_left q h4
  have hc : min B (q*4)=min B (q*min B 4) := by
    rw [← cap_mul_compat B q 4 hB, Nat.min_eq_right hq]
  rw [cap_add_degree a B _ 2 (by omega) hB]
  change min B (P+T+(a-2)+L) ≤ min B (q*capped a B 2)
  exact Nat.le_trans hsum (by rw [hc]; omega)

theorem actual_two_stage_transfer (b a B P T S j d L C : Nat)
    (hb : b≤a) (ha : 2≤a) (hB : 1≤B)
    (hPB : P≤B) (hTB : T≤B) (hSB : S≤B)
    (hp : 1≤P) (ht : 1≤T) (hs : 1≤S)
    (hj : 1≤j) (hd : 1≤d) (hL : 1≤L)
    (wP wT : Bits) (source : checkPackedClock a P j wP=true)
    (target : checkPackedClock b T d wT=true)
    (wrapper : S≤min B (C*capped (P+T+(a-2)+L) B C)) :
    checkPackedClock a S (C*(j+d+L+3))
      (makePaidClock a S (C*(j+d+L+3)))=true := by
  have hp0 := actual_packed_cap source
  have hpn := cap_nested a B P j (by omega) hp hPB
  rw [hp0] at hpn
  have hpc : P≤capped a B j := by omega
  have ht0 := actual_packed_cap target
  have htm := cap_base_mono b a T d hb
  have htl := cap_le a T d ht
  have ht1 : capped a T d=T := by omega
  have htn := cap_nested a B T d (by omega) ht hTB
  rw [ht1] at htn
  have htc : T≤capped a B d := by omega
  have hsum := cap_two_stage_sum a B P T j d L ha hB hj hd hL hpc htc
  have hpow := cap_compose a B (j+d+L+2) (P+T+(a-2)+L) (by omega) hB hsum C
  have hcapped : min B C ≤ capped a B C := by
    have g := cap_growth a B C ha hB
    omega
  have hmul := Nat.mul_le_mul hcapped hpow
  have hcap : min B (C*capped (P+T+(a-2)+L) B C) =
      min B (min B C*capped (P+T+(a-2)+L) B C) := by
    rw [← cap_mul_compat B C (capped (P+T+(a-2)+L) B C) hB,
      Nat.min_eq_right (cap_le _ _ _ hB)]
  have e : C+(j+d+L+2)*C=C*(j+d+L+3) := by
    rw [show j+d+L+3=(j+d+L+2)+1 by omega, Nat.mul_succ, Nat.mul_comm C (j+d+L+2)]
    omega
  have hbound : S≤capped a B (C*(j+d+L+3)) := by
    rw [hcap] at wrapper
    rw [← e,cap_add_degree a B C ((j+d+L+2)*C) (by omega) hB]
    omega
  apply makePaidClock_accept _ _ _ hs
  rw [← cap_nested a B S (C*(j+d+L+3)) (by omega) hs hSB]
  exact Nat.min_eq_left hbound

#print axioms cap_two_stage_sum
#print axioms actual_two_stage_transfer

#print axioms cap_le
#print axioms cap_pos
#print axioms cap_step_mono
#print axioms cap_degree_mono
#print axioms cap_base_mono
#print axioms cap_mul_compat
#print axioms cap_add_degree
#print axioms cap_nested
#print axioms cap_growth
#print axioms cap_compose
#print axioms cap_host_sum
#print axioms capped_wrapper_transfer
#print axioms actual_packed_cap
#print axioms makePaidClock_accept
#print axioms actual_packed_transfer
#print axioms actual_new_packet_length
end ROOT2151
