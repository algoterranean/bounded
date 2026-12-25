import PaperIIIProfileFiber

set_option maxHeartbeats 4000000
set_option linter.unnecessarySimpa false
namespace ATG.PaperIIICatalan
open Finset
noncomputable section

def lowSet (j:Nat) : Finset Nat := range j
def highSet (n i:Nat) : Finset Nat := (range n).filter (fun z=>i<z)

theorem low_high_disjoint {n i j : Nat} (h:j ≤ i) :
    Disjoint (lowSet j) (highSet n i) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  simp [lowSet,highSet] at ha hb
  omega

theorem highSet_card {n i : Nat} (hi:i<n) :
    (highSet n i).card=n-(i+1) := by
  have he : highSet n i=range n \ range (i+1) := by
    ext a
    simp [highSet]
    omega
  rw [he,Finset.card_sdiff_of_subset (range_mono (by omega)),card_range,card_range]

structure ExtraSets (n i j : Nat) where
  L : Finset Nat
  R : Finset Nat
  Lsub : L⊆lowSet j
  Rsub : R⊆highSet n i
  same : L.card=R.card

@[ext] theorem ExtraSets.ext' {n i j : Nat} {x y : ExtraSets n i j}
    (hL:x.L=y.L) (hR:x.R=y.R) : x=y := by cases x; cases y; simp_all

def extraOfProfile {n i j : Nat} (x : ProfileFiber n i j) : ExtraSets n i j := by
  let L:=x.val.val.L.toFinset.erase j
  let R:=x.val.val.R.toFinset.erase i
  refine ⟨L,R,?_,?_,?_⟩
  · intro a ha
    have hh: a≠j ∧ a∈x.val.val.L := by simpa [L] using ha
    simp [lowSet]
    exact lt_of_le_of_ne (x.property.2.2.2 a hh.2) hh.1
  · intro a ha
    have hh: a≠i ∧ a∈x.val.val.R := by simpa [R] using ha
    simp [highSet]
    exact ⟨x.val.val.Rbound a hh.2,lt_of_le_of_ne (x.property.2.2.1 a hh.2) hh.1.symm⟩
  · dsimp [L,R]
    rw [card_erase_of_mem (by simpa using x.property.2.1),
      card_erase_of_mem (by simpa using x.property.1),
      List.toFinset_card_of_nodup x.val.val.Lsort.nodup,
      List.toFinset_card_of_nodup x.val.val.Rsort.nodup,x.val.val.matchLR.length_eq]

def profileOfExtra {n i j : Nat} (hi:i<n) (hj:j<n) (h:j ≤ i)
    (x : ExtraSets n i j) : ProfileFiber n i j := by
  let L:=insert j x.L
  let R:=insert i x.R
  have hL : ∀ a∈L,a≤j := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact le_rfl
    · have hh:=x.Lsub ha
      simpa [lowSet] using (show a<j from by simpa [lowSet] using hh).le
  have hR : ∀ a∈R,i≤a ∧ a<n := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨le_rfl,hi⟩
    · have hh:=x.Rsub ha
      simp [highSet] at hh
      exact ⟨hh.2.le,hh.1⟩
  have hLj:j∉x.L := by intro hh; have he:=x.Lsub hh; simpa [lowSet] using he
  have hRi:i∉x.R := by intro hh; have he:=x.Rsub hh; simpa [highSet] using he
  have hlen : L.sort.length=R.sort.length := by
    rw [Finset.length_sort,Finset.length_sort]
    change (insert j x.L).card=(insert i x.R).card
    rw [card_insert_of_notMem hLj,card_insert_of_notMem hRi,x.same]
  let e : Endpoints n := ⟨L.sort,R.sort,L.sortedLT_sort.pairwise,R.sortedLT_sort.pairwise,
    fun a ha=>(hL a ((Finset.mem_sort (· ≤ ·)).mp ha)).trans_lt hj,
    fun a ha=>(hR a ((Finset.mem_sort (· ≤ ·)).mp ha)).2,
    List.forall₂_of_length_eq_of_get hlen (fun k hk hk' =>
      (hL _ ((Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _))).trans
        (h.trans (hR _ ((Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _))).1))⟩
  refine ⟨⟨e,?_⟩,?_,?_,?_,?_⟩
  · intro hn
    have hm : j∈e.L:=by simp [e,L]
    simp [hn] at hm
  · simp [e,R]
  · simp [e,L]
  · intro a ha
    exact (hR a ((Finset.mem_sort (· ≤ ·)).mp ha)).1
  · intro a ha
    exact hL a ((Finset.mem_sort (· ≤ ·)).mp ha)

theorem extra_profileEquiv {n i j : Nat} (hi:i<n) (hj:j<n) (h:j ≤ i) :
    Nonempty (ProfileFiber n i j ≃ ExtraSets n i j) := by
  refine ⟨⟨extraOfProfile,profileOfExtra hi hj h,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    apply Endpoints.ext'
    · change (insert j (x.val.val.L.toFinset.erase j)).sort=x.val.val.L
      rw [Finset.insert_erase (by simpa using x.property.2.1)]
      exact (Finset.sortedLT_sort _).eq_of_mem_iff x.val.val.Lsort.sortedLT (by simp)
    · change (insert i (x.val.val.R.toFinset.erase i)).sort=x.val.val.R
      rw [Finset.insert_erase (by simpa using x.property.1)]
      exact (Finset.sortedLT_sort _).eq_of_mem_iff x.val.val.Rsort.sortedLT (by simp)
  · intro x
    apply ExtraSets.ext'
    · change ((insert j x.L).sort.toFinset.erase j)=x.L
      rw [Finset.sort_toFinset,Finset.erase_insert]
      intro hh
      have he:=x.Lsub hh
      simpa [lowSet] using he
    · change ((insert i x.R).sort.toFinset.erase i)=x.R
      rw [Finset.sort_toFinset,Finset.erase_insert]
      intro hh
      have he:=x.Rsub hh
      simpa [highSet] using he

def separatedDomain (n i j : Nat) : Finset Nat := lowSet j ∪ highSet n i
abbrev ChooseFiber (n i j : Nat) := {s : Finset Nat // s∈(separatedDomain n i j).powersetCard j}

/-- A complement on the left converts equal optional cardinalities to
one ordinary j-element subset of a disjoint union. -/
def choiceOfExtra {n i j : Nat} (h:j ≤ i) (x : ExtraSets n i j) : ChooseFiber n i j := by
  let A:=lowSet j \ x.L
  let B:=x.R
  have hd : Disjoint A B := (low_high_disjoint (n:=n) h).mono
    (by intro a ha; exact (mem_sdiff.mp ha).1) x.Rsub
  refine ⟨A∪B,mem_powersetCard.mpr ⟨?_,?_⟩⟩
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact mem_union_left _ (mem_sdiff.mp ha).1
    · exact mem_union_right _ (x.Rsub ha)
  · rw [card_union_of_disjoint hd,card_sdiff_of_subset x.Lsub]
    have hh:=card_le_card x.Lsub
    simp [lowSet] at hh
    dsimp [B]
    rw [← x.same]
    simp [lowSet]
    omega

def extraOfChoice {n i j : Nat} (h:j ≤ i) (x : ChooseFiber n i j) : ExtraSets n i j := by
  let A:=x.val∩lowSet j
  let B:=x.val∩highSet n i
  have he := mem_powersetCard.mp x.property
  have hd : Disjoint A B := (low_high_disjoint (n:=n) h).mono
    Finset.inter_subset_right Finset.inter_subset_right
  have hu : A∪B=x.val := by
    ext a
    simp only [A,B,mem_union,mem_inter]
    constructor
    · rintro (⟨ha,_⟩|⟨ha,_⟩) <;> exact ha
    · intro ha
      rcases mem_union.mp (he.1 ha) with hl|hr
      · exact Or.inl ⟨ha,hl⟩
      · exact Or.inr ⟨ha,hr⟩
  refine ⟨lowSet j \ A,B,Finset.sdiff_subset,Finset.inter_subset_right,?_⟩
  rw [card_sdiff_of_subset Finset.inter_subset_right]
  have hac := card_union_of_disjoint hd
  rw [hu,he.2] at hac
  rw [show (lowSet j).card=j from by simp [lowSet]]
  change j-A.card=B.card
  omega

theorem extra_choiceEquiv {n i j : Nat} (h:j ≤ i) :
    Nonempty (ExtraSets n i j ≃ ChooseFiber n i j) := by
  have hd := Finset.disjoint_left.mp (low_high_disjoint (n:=n) h)
  refine ⟨⟨choiceOfExtra h,extraOfChoice h,?_,?_⟩⟩
  · intro x
    apply ExtraSets.ext'
    · ext a
      simp only [extraOfChoice,choiceOfExtra,mem_sdiff,mem_union,mem_inter]
      constructor
      · rintro ⟨ha,hnot⟩
        by_contra hn
        exact hnot ⟨Or.inl ⟨ha,hn⟩,ha⟩
      · intro ha
        have hl:=x.Lsub ha
        refine ⟨hl,?_⟩
        rintro ⟨hb,_⟩
        rcases hb with hb|hb
        · exact hb.2 ha
        · exact hd hl (x.Rsub hb)
    · ext a
      simp only [extraOfChoice,choiceOfExtra,mem_sdiff,mem_union,mem_inter]
      constructor
      · rintro ⟨ha,hb⟩
        rcases ha with ha|ha
        · exact False.elim (hd ha.1 hb)
        · exact ha
      · intro ha
        exact ⟨Or.inr ha,x.Rsub ha⟩
  · intro x
    apply Subtype.ext
    ext a
    simp only [extraOfChoice,choiceOfExtra,mem_sdiff,mem_union,mem_inter]
    have he := mem_powersetCard.mp x.property
    constructor
    · rintro (⟨hl,hh⟩|⟨ha,_⟩)
      · by_contra hn
        exact hh ⟨hl,fun h=>hn h.1⟩
      · exact ha
    · intro ha
      rcases mem_union.mp (he.1 ha) with hl|hr
      · exact Or.inl ⟨hl,fun h=>h.2 ⟨ha,hl⟩⟩
      · exact Or.inr ⟨ha,hr⟩

theorem profile_separated_card {n i j : Nat} (hi:i<n) (hj:j<n) (h:j ≤ i) :
    Fintype.card (ProfileFiber n i j)=(n-i-1+j).choose j := by
  obtain ⟨e⟩:=extra_profileEquiv hi hj h
  obtain ⟨f⟩:=extra_choiceEquiv (n:=n) h
  rw [Fintype.card_congr (e.trans f)]
  rw [Fintype.card_coe,card_powersetCard]
  unfold separatedDomain
  rw [card_union_of_disjoint (low_high_disjoint h),highSet_card hi]
  simp [lowSet]
  congr 1
  omega

end
end ATG.PaperIIICatalan

#print axioms ATG.PaperIIICatalan.low_high_disjoint
#print axioms ATG.PaperIIICatalan.highSet_card
#print axioms ATG.PaperIIICatalan.ExtraSets.ext'
#print axioms ATG.PaperIIICatalan.extra_profileEquiv
#print axioms ATG.PaperIIICatalan.extra_choiceEquiv
#print axioms ATG.PaperIIICatalan.profile_separated_card
