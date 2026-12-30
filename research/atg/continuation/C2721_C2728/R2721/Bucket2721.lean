import Slices2721
namespace R2721
variable {S L : Type} [DecidableEq L]
def bucket (s : List S) (lab : S→L) (l : L) := s.filter (fun x=>decide (lab x=l))

theorem bucket_count_mono (s : List S) (p:S→Bool) (lab:S→L) (l:L) :
    (bucket (s.filter p) lab l).length≤(bucket s lab l).length := by
  unfold bucket
  rw [List.filter_filter]
  exact count_mono s _ _ (by intro x hx h; simp at h; simp [h.1])

theorem covered_capacity (s : List S) (ls : List L) (lab : S→L) (B : Nat)
    (cover : ∀ x∈s,lab x∈ls) (cap : ∀ l∈ls,(bucket s lab l).length≤B) :
    s.length≤ls.length*B := by
  induction ls generalizing s with
  | nil =>
    cases s with
    | nil => simp
    | cons x xs => have h:=cover x (by simp); simp at h
  | cons l ls ih =>
    let p : S→Bool := fun x=>decide (lab x=l)
    let rest := s.filter (fun x=>!p x)
    have hc : ∀ x∈rest,lab x∈ls := by
      intro x hx
      have hh := List.mem_filter.mp hx
      have hne : lab x≠l := by simpa [p] using hh.2
      exact (List.mem_cons.mp (cover x hh.1)).resolve_left hne
    have hp : ∀ k∈ls,(bucket rest lab k).length≤B := by
      intro k hk
      exact Nat.le_trans (bucket_count_mono s (fun x=>!p x) lab k) (cap k (by simp [hk]))
    have hr := ih rest hc hp
    have he := count_split s p
    have hl := cap l (by simp)
    change yesCount s p≤B at hl
    change yesCount s (fun x=>!p x)≤ls.length*B at hr
    simp only [List.length_cons,Nat.succ_mul]
    omega

theorem max_bucket (s : List S) (ls : List L) (lab : S→L)
    (hne : ls≠[]) : ∃ l∈ls,∀ k∈ls,(bucket s lab k).length≤(bucket s lab l).length := by
  induction ls with
  | nil => contradiction
  | cons l ls ih =>
    by_cases ht : ls=[]
    · subst ls; exact ⟨l,by simp,by simp⟩
    · obtain ⟨k,hk,hmax⟩ := ih ht
      by_cases hc : (bucket s lab l).length≤(bucket s lab k).length
      · refine ⟨k,by simp [hk],?_⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl|hx
        · exact hc
        · exact hmax x hx
      · refine ⟨l,by simp,?_⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl|hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax x hx) (by omega)

theorem select_bucket (s : List S) (ls : List L) (lab : S→L)
    (hne : s≠[]) (cover : ∀ x∈s,lab x∈ls) :
    ∃ l∈ls,s.length≤ls.length*(bucket s lab l).length := by
  have hl : ls≠[] := by
    intro he; subst ls
    cases s with
    | nil => contradiction
    | cons x xs => have h:=cover x (by simp); simp at h
  obtain ⟨l,hm,hmax⟩ := max_bucket s ls lab hl
  exact ⟨l,hm,covered_capacity s ls lab _ cover hmax⟩
#print axioms bucket_count_mono
#print axioms covered_capacity
#print axioms max_bucket
#print axioms select_bucket
end R2721
