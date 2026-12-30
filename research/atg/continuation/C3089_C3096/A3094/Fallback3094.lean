import Core3086
namespace A3094
open ATG.PaperII

def keyHeader (u : Word) : Word := List.replicate u.length true ++ [false] ++ u

theorem key_header_stop (u a : Word) :
    (keyHeader u ++ a)[u.length]? = some false := by
  simp [keyHeader,List.append_assoc]

theorem key_header_stroke (u a : Word) (i : Nat) (h : i < u.length) :
    (keyHeader u ++ a)[i]? = some true := by
  simp only [keyHeader,List.append_assoc]
  rw [List.getElem?_append_left (by simpa using h)]
  simp [List.getElem?_replicate,h]

/-- Prefix-free literal arbitrary raw key; no common bound on lengths. -/
theorem key_header_inj (u v a b : Word) (h : keyHeader u++a=keyHeader v++b) : u=v := by
  have he : u.length = v.length := by
    by_cases he : u.length = v.length
    · exact he
    rcases Nat.lt_or_gt_of_ne he with hl|hg
    · have h1 := key_header_stop u a
      have h2 := key_header_stroke v b u.length hl
      rw [h,h2] at h1
      contradiction
    · have h1 := key_header_stop v b
      have h2 := key_header_stroke u a v.length hg
      rw [← h,h2] at h1
      contradiction
  unfold keyHeader at h
  rw [he] at h
  simp only [List.append_assoc,List.append_cancel_left_eq] at h
  have ht := congrArg (List.take u.length) h
  simpa [he.symm] using ht

/-- Actual historical marked acceptance binds the entire self-delimited core key.
    Different lengths cannot masquerade as the same key even if total width
    is equal or an adversary appends more data. -/
theorem accepted_key_matches (B F : CNF) (u v tail : Word)
    (hp : 0 < formulaWidth B+formulaWidth F)
    (units : ∀ i (hi : i < (keyHeader u).length),
      [⟨i,(keyHeader u)[i]⟩] ∈ B)
    (hv : RawParser.verify (encodeCNF (A3086.wrapped B F))
      ((keyHeader v++tail)++[true]) = true) : u=v := by
  have hpre : keyHeader u <+: keyHeader v++tail :=
    List.prefix_iff_getElem?.mpr (fun i hi =>
      A3086.prefix_unit_binding B F _ _ _ hp (units i hi) hv)
  obtain ⟨rest,hr⟩ := hpre
  exact key_header_inj u v rest tail hr

def findMenu (V : Word → Word → Bool) (g : Nat → Word) (menu : Nat → List Word) (m : Nat) :
    Option Word := (menu m).find? (V (g m))

def picked (V : Word → Word → Bool) (g : Nat → Word) (menu : Nat → List Word) (m : Nat) :
    Word := (findMenu V g menu m).getD []

theorem menu_found_valid (V : Word → Word → Bool) (g : Nat → Word)
    (menu : Nat → List Word) (m : Nat) (h : (findMenu V g menu m).isSome=true) :
    V (g m) (picked V g menu m)=true := by
  unfold findMenu at h
  cases he : (menu m).find? (V (g m)) with
  | none => simp [he] at h
  | some w =>
    have hv := List.find?_some he
    simpa [picked,findMenu,he] using hv

theorem menu_hit (V : Word → Word → Bool) (g : Nat → Word) (menu : Nat → List Word)
    (m : Nat) (w : Word) (hw : w∈menu m) (hv : V (g m) w=true) :
    (findMenu V g menu m).isSome=true := by
  unfold findMenu
  cases he : (menu m).find? (V (g m)) with
  | none =>
    have hf := List.find?_eq_none.mp he w hw
    simp [hv] at hf
  | some a => rfl

/-- Finite-width actual fallback evaluator branch, or certified finite residual.
    No periodicity, cap-time condition, or known last fallback success. -/
theorem fallback_or_count (g : Nat → Word) (h : Nat→Nat→Word)
    (menu : Nat → List Word) (S : Nat→Prop) (B : Nat)
    (hinf : InfiniteOn S)
    (actualModes : ∀ j m, S m → RawParser.verify (g m) (h j m)=true →
      h j m ∈ menu m ∨ m≤B) :
    InfiniteOn (fun m => S m ∧ RawParser.verify (g m)
      (picked RawParser.verify g menu m)=true) ∨
    (InfiniteOn (fun m => S m ∧ (findMenu RawParser.verify g menu m).isNone=true) ∧
    CountModulus RawParser.verify h g
      (fun m => S m ∧ (findMenu RawParser.verify g menu m).isNone=true) (fun _ => some (B+1))) := by
  let active := fun m => S m ∧ (findMenu RawParser.verify g menu m).isSome=true
  by_cases ha : InfiniteOn active
  · left
    intro n
    obtain ⟨m,hm,hs,h⟩ := ha n
    exact ⟨m,hm,hs,menu_found_valid _ _ _ _ h⟩
  · right
    unfold InfiniteOn at ha
    obtain ⟨n,hn⟩ := Classical.not_forall.mp ha
    constructor
    · intro k
      obtain ⟨m,hm,hs⟩ := hinf (max k n)
      refine ⟨m,by omega,hs,?_⟩
      cases he : findMenu RawParser.verify g menu m with
      | none => rfl
      | some w => exact False.elim (hn ⟨m,by omega,hs,by simp [he]⟩)
    · intro j _
      refine ⟨B+1,rfl,List.range (B+1),List.nodup_range,by simp,?_⟩
      intro m hm hv
      apply List.mem_range.mpr
      rcases actualModes j m hm.1 hv with hmem|hle
      · have hf := menu_hit _ _ _ _ _ hmem hv
        cases he : findMenu RawParser.verify g menu m <;> simp_all
      · omega

#print axioms key_header_stop
#print axioms key_header_stroke
#print axioms key_header_inj
#print axioms accepted_key_matches
#print axioms menu_found_valid
#print axioms menu_hit
#print axioms fallback_or_count
end A3094
