import Std

namespace ATG.PrefixCapacity

/-- All exact-length bit words, in outermost-bit-first order. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem word_mem (n : Nat) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w =>
      cases b <;> simp [words, ih]

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    constructor
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp ih).imp (fun h he => h (List.cons.inj he).2)
    · constructor
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact (List.nodup_iff_pairwise_ne.mp ih).imp (fun h he => h (List.cons.inj he).2)
      · intro x hx y hy
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
        simp

def slots (n : Nat) (u : List Bool) : List (List Bool) :=
  if u.length ≤ n then (words (n-u.length)).map (u ++ ·) else []

theorem slots_mem (n : Nat) (u w : List Bool) :
    w ∈ slots n u ↔ w.length = n ∧ ∃ t, w = u ++ t := by
  unfold slots
  split
  · rename_i h
    simp only [List.mem_map, word_mem]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simp; omega, t, rfl⟩
    · rintro ⟨hl, t, rfl⟩
      exact ⟨t, by simp at hl; omega, rfl⟩
  · rename_i h
    simp
    rintro hl t rfl
    simp at hl
    omega

theorem slots_length (n : Nat) (u : List Bool) (h : u.length ≤ n) :
    (slots n u).length = 2^(n-u.length) := by
  simp [slots, h, words_length]

theorem slots_nodup (n : Nat) (u : List Bool) : (slots n u).Nodup := by
  unfold slots
  split
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.nodup_iff_pairwise_ne.mp (words_nodup _)).imp
    intro a b h he
    exact h (List.append_cancel_left he)
  · simp

/-- Prefix sets are laminar. Both prefixes of one word must be comparable. -/
theorem compare_prefix {u v a b : List Bool} (h : u ++ a = v ++ b) :
    (∃ t, v = u ++ t) ∨ (∃ t, u = v ++ t) := by
  induction u generalizing v with
  | nil => exact Or.inl ⟨v,rfl⟩
  | cons x u ih =>
    cases v with
    | nil => exact Or.inr ⟨x::u,rfl⟩
    | cons y v =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases ih h with ⟨t,ht⟩ | ⟨t,ht⟩
      · exact Or.inl ⟨t, by simp [ht]⟩
      · exact Or.inr ⟨t, by simp [ht]⟩

theorem laminar_slots (n : Nat) (u v : List Bool) (hu : u.length ≤ v.length) :
    (∀ w, w ∈ slots n v → w ∈ slots n u) ∨
    (∀ w, w ∈ slots n v → w ∉ slots n u) := by
  classical
  by_cases hx : ∃ w, w ∈ slots n v ∧ w ∈ slots n u
  · obtain ⟨w,hv,hw⟩ := hx
    obtain ⟨_,a,ha⟩ := (slots_mem n u w).mp hw
    obtain ⟨_,b,hb⟩ := (slots_mem n v w).mp hv
    have hpre : ∃ t, v = u ++ t := by
      rcases compare_prefix (ha.symm.trans hb) with h | ⟨t, ht⟩
      · exact h
      · have hl : t.length = 0 := by rw [ht, List.length_append] at hu; omega
        have he : t = [] := List.length_eq_zero_iff.mp hl
        exact ⟨[], by simpa [he] using ht.symm⟩
    obtain ⟨t,ht⟩ := hpre
    left
    intro z hz
    obtain ⟨hl,s,hs⟩ := (slots_mem n v z).mp hz
    exact (slots_mem n u z).mpr ⟨hl,t++s,by simp [hs,ht,List.append_assoc]⟩
  · exact Or.inr (fun w hv hu => hx ⟨w,hv,hu⟩)

/-- Ordered list matching: identical requests may repeat; outputs may not. -/
inductive Assigned (n : Nat) : List (List Bool) → List (List Bool) → Prop
  | nil : Assigned n [] []
  | cons : w ∈ slots n u → Assigned n us ws → Assigned n (u::us) (w::ws)

def overlap (n : Nat) (u v : List Bool) : Bool :=
  (slots n v).any (fun w => decide (w ∈ slots n u))

def demand (n : Nat) (u : List Bool) (us : List (List Bool)) : Nat :=
  (us.filter (overlap n u)).length

theorem assigned_count {n : Nat} {us ws : List (List Bool)}
    (ha : Assigned n us ws) (u : List Bool)
    (ho : ∀ v, v ∈ us → u.length ≤ v.length) :
    (ws.filter (fun w => decide (w ∈ slots n u))).length = demand n u us := by
  induction ha with
  | nil => rfl
  | @cons v w vs xs hw ht ih =>
    have htail := ih (fun z hz => ho z (by simp [hz]))
    have hb : decide (w ∈ slots n u) = overlap n u v := by
      rcases laminar_slots n u v (ho v (by simp)) with hs | hd
      · have hx := hs w hw
        have hy : overlap n u v = true := List.any_eq_true.mpr ⟨w,hw,by simpa using hx⟩
        simp [hx,hy]
      · have hx := hd w hw
        have hy : overlap n u v = false :=
          List.any_eq_false.mpr (fun a ha => by simp [hd a ha])
        simp [hx,hy]
    simp only [demand, List.filter_cons]
    rw [hb]
    unfold demand at htail
    split <;> simp [htail]

/-- Finite cardinal inequality, proved by erasing the matched item. -/
theorem length_le_subset {A : Type} [DecidableEq A] (xs ys : List A)
    (nd : xs.Nodup) (sub : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have hh : x ∈ ys := sub x (by simp)
    have hsub : ∀ z, z ∈ xs → z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := by
        intro h
        subst z
        exact hn hz
      exact (List.mem_erase_of_ne hne).2 (sub z (by simp [hz]))
    have hl := ih (ys.erase x) ht hsub
    rw [List.length_erase_of_mem hh] at hl
    have hp := List.length_pos_iff.mpr (List.ne_nil_of_mem hh)
    simp only [List.length_cons]
    omega

/-- Broad requests precede narrower requests. Each request has sufficient
slots for itself and all later requests with overlapping slot sets.
Tail-first assignment therefore finds distinct slots. -/
def capacities (n : Nat) : List (List Bool) → Prop
  | [] => True
  | u :: us => demand n u us < (slots n u).length ∧ capacities n us

theorem assign_distinct (n : Nat) (us : List (List Bool))
    (order : us.Pairwise (fun a b => a.length ≤ b.length))
    (cap : capacities n us) :
    ∃ ws, Assigned n us ws ∧ ws.Nodup := by
  induction us with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons u us ih =>
    obtain ⟨ho, ht⟩ := List.pairwise_cons.mp order
    obtain ⟨hc, hct⟩ := cap
    obtain ⟨ws,ha,hn⟩ := ih ht hct
    have count := assigned_count ha u ho
    have hf : ∃ w, w ∈ slots n u ∧ w ∉ ws := by
      classical
      by_cases h : ∃ w, w ∈ slots n u ∧ w ∉ ws
      · exact h
      · exfalso
        have hs : ∀ w, w ∈ slots n u → w ∈ ws := by
          intro w hw
          by_cases hmem : w ∈ ws
          · exact hmem
          · exact False.elim (h ⟨w,hw,hmem⟩)
        have hle := length_le_subset (slots n u) (ws.filter (fun w => decide (w ∈ slots n u)))
          (slots_nodup n u) (fun w hw => List.mem_filter.mpr ⟨hs w hw, by simpa using hw⟩)
        omega
    obtain ⟨w,hw,hnw⟩ := hf
    exact ⟨w::ws, .cons hw ha, List.nodup_cons.mpr ⟨hnw,hn⟩⟩

/-- Conversely, any distinct assignment obeys the same local capacities. -/
theorem capacities_necessary {n : Nat} {us ws : List (List Bool)}
    (ha : Assigned n us ws) (nd : ws.Nodup)
    (order : us.Pairwise (fun a b => a.length ≤ b.length)) :
    capacities n us := by
  induction ha with
  | nil => trivial
  | @cons u w us ws hw ha ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp nd
    obtain ⟨ho, ht⟩ := List.pairwise_cons.mp order
    have hcnt := assigned_count ha u ho
    let filtered := ws.filter (fun x => decide (x ∈ slots n u))
    have hfilnd : filtered.Nodup := List.Nodup.sublist List.filter_sublist hnd
    have hwfil : w ∉ filtered := by
      intro h
      exact hn (List.mem_filter.mp h).1
    have hallnd : (w::filtered).Nodup := List.nodup_cons.mpr ⟨hwfil,hfilnd⟩
    have hsub : ∀ x, x ∈ w::filtered → x ∈ slots n u := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hw
      · exact of_decide_eq_true (List.mem_filter.mp hx).2
    have hle := length_le_subset (w::filtered) (slots n u) hallnd hsub
    change demand n u us < (slots n u).length ∧ capacities n us
    constructor
    · change filtered.length = _ at hcnt
      simp only [List.length_cons] at hle
      omega
    · exact ih hnd ht

theorem ordered_capacity_iff (n : Nat) (us : List (List Bool))
    (order : us.Pairwise (fun a b => a.length ≤ b.length)) :
    (∃ ws, Assigned n us ws ∧ ws.Nodup) ↔ capacities n us := by
  constructor
  · rintro ⟨ws,ha,hn⟩
    exact capacities_necessary ha hn order
  · exact assign_distinct n us order

#print axioms slots_length
#print axioms laminar_slots
#print axioms assigned_count
#print axioms assign_distinct
#print axioms ordered_capacity_iff
end ATG.PrefixCapacity
