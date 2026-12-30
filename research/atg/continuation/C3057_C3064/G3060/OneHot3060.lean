import Std
namespace ATG.OneHot3060

def menu : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (menu n).map (false :: ·) ++ [true :: List.replicate n false]

def sparse : List Bool → Prop
  | [] => True
  | b::bs => sparse bs ∧ (b = true → ∀ x ∈ bs, x = false)

theorem all_false_replicate (bs : List Bool) (h : ∀ x ∈ bs, x = false) :
    bs = List.replicate bs.length false := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [hb, List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    exact ht

theorem sparse_mem (bs : List Bool) (h : sparse bs) :
    bs ∈ menu bs.length := by
  induction bs with
  | nil => simp [menu]
  | cons b bs ih =>
    obtain ⟨hs,hb⟩ := h
    cases b
    · simp only [List.length_cons, menu, List.mem_append, List.mem_map]
      exact Or.inl ⟨bs,ih hs,rfl⟩
    · simp only [List.length_cons, menu, List.mem_append, List.mem_singleton]
      exact Or.inr (congrArg (true :: ·) (all_false_replicate bs (hb rfl)))

theorem menu_len (n : Nat) : (menu n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [menu,ih,Nat.add_assoc]

theorem sparse_replicate (n:Nat) : sparse (List.replicate n false) := by
  induction n with
  | zero => simp [sparse]
  | succ n ih => simp [List.replicate_succ,sparse,ih]

theorem menu_sound (n : Nat) (bs : List Bool) (h : bs ∈ menu n) :
    sparse bs ∧ bs.length = n := by
  induction n generalizing bs with
  | zero =>
    simp [menu] at h
    subst bs
    simp [sparse]
  | succ n ih =>
    simp only [menu,List.mem_append,List.mem_map,List.mem_singleton] at h
    rcases h with ⟨xs,hx,rfl⟩|rfl
    · obtain ⟨hs,hl⟩ := ih xs hx
      simp [sparse,hs,hl]
    · simp [sparse,sparse_replicate]

#print axioms all_false_replicate
#print axioms sparse_mem
#print axioms menu_len
#print axioms sparse_replicate
#print axioms menu_sound
end ATG.OneHot3060
