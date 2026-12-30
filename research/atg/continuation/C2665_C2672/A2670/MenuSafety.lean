import Std
namespace AnchorTag2670
abbrev Word := List Bool

def findGood (good : Word→Bool) : List Word→Word
  | []=>[]
  | w::ws=>if good w then w else findGood good ws

theorem find_good (good : Word→Bool) (ws : List Word)
    (h : ∃ w∈ws,good w=true) : good (findGood good ws)=true := by
  induction ws with
  | nil => simp at h
  | cons w ws ih =>
      by_cases hw : good w=true
      · simpa [findGood,hw] using hw
      · have hh : ∃ a∈ws,good a=true := by
          obtain ⟨a,ha,hg⟩ := h
          rcases List.mem_cons.mp ha with he|he
          · rw [he] at hg;contradiction
          · exact ⟨a,he,hg⟩
        simpa [findGood,hw] using ih hh

/-- Hardness only invoked for one fixed unary menu scanner. Formula and
receipt remain universally arbitrary; no enumeration of their recipes. -/
theorem witness_menu_safety (good : Nat→Word→Bool) (dec : Nat→Word→Word)
    (menu : Nat→List Word) (accept : Nat→Word→Word→Bool) (val : Word→Word→Bool)
    (transport : ∀ m F c w, accept m F c=true → val F w=true → good m (dec m w)=true)
    (hard : ∃ N,∀ m≥N,good m (findGood (good m) ((menu m).map (dec m)))=false) :
    ∃ N,∀ m≥N, ∀ F c w, w∈menu m → accept m F c=true → val F w=false := by
  obtain ⟨N,hN⟩ := hard
  refine ⟨N,fun m hm F c w hw ha=>?_⟩
  cases hv:val F w
  · rfl
  · have hd := transport m F c w ha hv
    have hh : ∃ x∈(menu m).map (dec m),good m x=true :=
      ⟨dec m w,List.mem_map.mpr ⟨w,hw,rfl⟩,hd⟩
    have hg := find_good (good m) _ hh
    rw [hN m hm] at hg
    contradiction

#print axioms find_good
#print axioms witness_menu_safety
end AnchorTag2670
