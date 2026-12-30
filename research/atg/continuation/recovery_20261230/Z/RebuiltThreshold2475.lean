import Std
/-! Rebuilt finite threshold/repair core, not byte-identical historical file. -/
namespace RebuiltThreshold2475
abbrev Entry (W : Type) := Nat × W
def indices {W : Type} (p : List (Entry W)) : List Nat := p.map Prod.fst
def valid {W : Type} (V : Nat → W → Prop) (n : Nat) (p : List (Entry W)) : Prop :=
  (indices p).Nodup ∧ ∀ e ∈ p, e.1 < n ∧ V e.1 e.2
def threshold {W : Type} (V : Nat → W → Prop) (n k : Nat) : Prop :=
  ∃ p : List (Entry W), valid V n p ∧ p.length = k
def repair {W : Type} (V : Nat → W → Prop) (n : Nat) (p : List (Entry W)) : Prop :=
  ∃ e : Entry W, e.1 < n ∧ V e.1 e.2 ∧ e.1 ∉ indices p

theorem nodup_subset_length (xs ys : List Nat) (hn : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
    have hay : a ∈ ys := hs (by simp)
    have hsub : xs ⊆ ys.erase a := by
      intro x hx
      have hne : x ≠ a := by intro h; subst x; exact ha hx
      exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem a hx))
    have h := ih (ys.erase a) hn' hsub
    rw [List.length_erase_of_mem hay] at h
    have hp : 0 < ys.length := List.length_pos_of_mem hay
    simp only [List.length_cons]
    omega

theorem extend_valid {W : Type} {V : Nat → W → Prop} {n : Nat} {p : List (Entry W)}
    {e : Entry W} (hp : valid V n p) (hbound : e.1 < n) (hval : V e.1 e.2)
    (hfresh : e.1 ∉ indices p) : valid V n (e::p) := by
  refine ⟨(List.nodup_cons).mpr ⟨hfresh,hp.1⟩,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hm
  · exact ⟨hbound,hval⟩
  · exact hp.2 u hm

theorem repair_to_threshold {W : Type} {V : Nat → W → Prop} {n : Nat} {p : List (Entry W)}
    (hp : valid V n p) (hr : repair V n p) : threshold V n (p.length+1) := by
  obtain ⟨e,hb,hv,hf⟩ := hr
  exact ⟨e::p,extend_valid hp hb hv hf,rfl⟩

def firstFresh {W : Type} (marked : List Nat) (q : List (Entry W)) : Option (Entry W) :=
  q.find? (fun e=> !marked.contains e.1)

theorem firstFresh_sound {W : Type} (marked : List Nat) (q : List (Entry W)) (e : Entry W)
    (h : firstFresh marked q = some e) : e ∈ q ∧ e.1 ∉ marked := by
  refine ⟨List.mem_of_find?_eq_some h,?_⟩
  have hf := List.find?_some (p:=fun e : Entry W => !marked.contains e.1) h
  simpa using hf

theorem firstFresh_exists {W : Type} (p q : List (Entry W))
    (hn : (indices q).Nodup) (hlen : p.length < q.length) :
    ∃ e, firstFresh (indices p) q = some e := by
  cases h : firstFresh (indices p) q with
  | some e => exact ⟨e,rfl⟩
  | none =>
    have no := List.find?_eq_none.mp h
    have hs : indices q ⊆ indices p := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
      by_cases hmem : e.1 ∈ indices p
      · exact hmem
      · exact False.elim (no e he (by simpa using hmem))
    have hle := nodup_subset_length (indices q) (indices p) hn hs
    simp only [indices,List.length_map] at hle
    omega

theorem threshold_project {W : Type} {V : Nat → W → Prop} {n : Nat} (p q : List (Entry W))
    (hq : valid V n q) (hlen : q.length = p.length+1) :
    ∃ e, firstFresh (indices p) q = some e ∧ e.1 < n ∧ V e.1 e.2 ∧ e.1 ∉ indices p := by
  obtain ⟨e,he⟩ := firstFresh_exists p q hq.1 (by omega)
  obtain ⟨hm,hfresh⟩ := firstFresh_sound _ _ _ he
  have hv := hq.2 e hm
  exact ⟨e,he,hv.1,hv.2,hfresh⟩

theorem adjacent_threshold_iff_repair {W : Type} {V : Nat → W → Prop} {n : Nat} (p : List (Entry W))
    (hp : valid V n p) : threshold V n (p.length+1) ↔ repair V n p := by
  constructor
  · rintro ⟨q,hq,hlen⟩
    obtain ⟨e,_,hb,hv,hf⟩ := threshold_project p q hq hlen
    exact ⟨e,hb,hv,hf⟩
  · exact repair_to_threshold hp

#print axioms nodup_subset_length
#print axioms threshold_project
#print axioms adjacent_threshold_iff_repair
end RebuiltThreshold2475
