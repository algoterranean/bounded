import Std
set_option linter.unusedSimpArgs false
namespace D2410
set_option linter.unusedVariables false

theorem subset_length {A : Type} [DecidableEq A] (xs ys : List A)
    (nd : xs.Nodup) (hs : ∀ a∈xs,a∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have n := List.nodup_cons.mp nd
    have hm : x∈ys := hs x (by simp)
    have hsub : ∀ a∈xs,a∈ys.erase x := by
      intro a ha
      apply (List.mem_erase_of_ne _).mpr
      · exact hs a (by simp [ha])
      · intro he
        subst a
        exact n.1 ha
    have h := ih (ys.erase x) n.2 hsub
    rw [List.length_erase_of_mem hm] at h
    have hpos : 0<ys.length := by
      cases ys with
      | nil => simp at hm
      | cons => simp
    simp;omega

theorem missing_row {A : Type} [DecidableEq A] (roster pre : List A)
    (nd : roster.Nodup) (big : pre.length<roster.length) :
    ∃ a∈roster,a∉pre := by
  classical
  by_cases h : ∃ a∈roster,a∉pre
  · exact h
  · apply False.elim
    have hs : ∀ a∈roster,a∈pre := by
      intro a ha
      by_cases ha' : a∈pre
      · exact ha'
      · exact False.elim (h ⟨a,ha,ha'⟩)
    have hh:=subset_length roster pre nd hs
    omega

-- Each pair is actual generated key plus paid generator time. This is
-- a lower cost, not a simulator of the positive/negative checker.
def cost {A : Type} [DecidableEq A] (query : A) : List (A×Nat) → Nat
  | [] => 0
  | (a,t)::more => t+if a=query then 0 else cost query more

theorem prefix_cost {A : Type} [DecidableEq A] (query : A)
    (pre tail : List (A×Nat)) (h : query∉pre.map Prod.fst) :
    (pre.map Prod.snd).sum ≤ cost query (pre++tail) := by
  induction pre with
  | nil => simp [cost]
  | cons v rest ih =>
    have hh : v.1≠query := by
      intro hq
      apply h
      simp [hq]
    have hr : query∉rest.map Prod.fst := by
      intro hr
      apply h
      simp [hr]
    rcases v with ⟨a,t⟩
    simp only [List.map_cons,List.sum_cons,List.cons_append,cost]
    rw [if_neg hh]
    exact Nat.add_le_add_left (ih hr) t

theorem some_row_exceeds {A : Type} [DecidableEq A] (roster : List A)
    (pre tail : List (A×Nat))
    (nd : roster.Nodup) (big : pre.length<roster.length)
    (slow : B<(pre.map Prod.snd).sum)
    (paid : A→Nat) (lower : ∀ a∈roster,cost a (pre++tail)≤paid a) :
    ∃ a∈roster,B<paid a := by
  obtain ⟨a,ha,hn⟩:=missing_row roster (pre.map Prod.fst) nd (by simp;exact big)
  exact ⟨a,ha,Nat.lt_of_lt_of_le slow (Nat.le_trans (prefix_cost a pre tail hn) (lower a ha))⟩

theorem no_batch {Row : Type} (paid : Row→Nat) (L : Nat)
    (huge : ∃ i,L<paid i)
    (extract : Row→Nat) (full : ∀ i,paid i≤extract i)
    (size : ∀ i,extract i≤L) : False := by
  obtain ⟨i,hi⟩:=huge
  exact Nat.not_lt_of_ge (Nat.le_trans (full i) (size i)) hi

def Threshold {Pack : Type} (Good : Pack→Prop) (count : Pack→Nat) (k : Nat) :=
  ∃ p,Good p∧k≤count p

theorem threshold_boundary {Pack Row : Type}
    (Good : Pack→Prop) (count : Pack→Nat) (marked : Pack→Row→Prop) (Pos : Row→Prop)
    (sound : ∀ p i,Good p→marked p i→Pos i)
    (extend : ∀ p i,Good p→Pos i→¬marked p i→∃ q,Good q∧count q=count p+1)
    (k : Nat) (hy : Threshold Good count k) (hn : ¬Threshold Good count (k+1)) :
    ∃ p,Good p ∧ count p=k ∧ ∀ i,marked p i↔Pos i := by
  obtain ⟨p,hp,hk⟩:=hy
  have hc : count p=k := by
    by_cases h : k+1≤count p
    · exact False.elim (hn ⟨p,hp,h⟩)
    · omega
  refine ⟨p,hp,hc,fun i=>⟨sound p i hp,?_⟩⟩
  intro hi
  classical
  by_cases hm : marked p i
  · exact hm
  · obtain ⟨q,hq,hcq⟩:=extend p i hp hi hm
    exact False.elim (hn ⟨q,hq,by omega⟩)

theorem saturation_boundary {Pack Row : Type}
    (Good : Pack→Prop) (count : Pack→Nat) (marked : Pack→Row→Prop) (Pos : Row→Prop)
    (sound : ∀ p i,Good p→marked p i→Pos i)
    (card : ∀ p q,Good p→Good q→(∀ i,marked p i→marked q i)→count p≤count q)
    (p : Pack) (hp : Good p) (hs : ∀ i,marked p i↔Pos i) :
    Threshold Good count (count p) ∧ ¬Threshold Good count (count p+1) := by
  refine ⟨⟨p,hp,by omega⟩,?_⟩
  rintro ⟨q,hq,hc⟩
  have hm := card q p hq hp (fun i hi=>(hs i).mpr (sound q i hq hi))
  omega

theorem residual_equiv {Pack Row Cert : Type}
    (Good : Pack→Prop) (marked : Pack→Row→Prop) (Pos : Row→Prop) (Neg : Pack→Cert→Prop)
    (sound : ∀ p i,Good p→marked p i→Pos i)
    (safe : ∀ p c,Neg p c→¬∃ i,¬marked p i ∧ Pos i)
    (cover : ∀ p,Good p→(¬∃ i,¬marked p i ∧ Pos i)→∃ c,Neg p c) :
    (∃ p,Good p∧∀ i,marked p i↔Pos i) ↔ ∃ p c,Good p∧Neg p c := by
  constructor
  · rintro ⟨p,hp,h⟩
    have hn : ¬∃ i,¬marked p i ∧ Pos i := by
      rintro ⟨i,hi,hp⟩
      exact hi ((h i).mpr hp)
    obtain ⟨c,hc⟩:=cover p hp hn
    exact ⟨p,c,hp,hc⟩
  · rintro ⟨p,c,hp,hc⟩
    refine ⟨p,hp,fun i=>⟨sound p i hp,?_⟩⟩
    intro hi
    classical
    by_cases hm:marked p i
    · exact hm
    · exact False.elim (safe p c hc ⟨i,hm,hi⟩)

#print axioms subset_length
#print axioms missing_row
#print axioms prefix_cost
#print axioms some_row_exceeds
#print axioms no_batch
#print axioms threshold_boundary
#print axioms saturation_boundary
#print axioms residual_equiv
end D2410
