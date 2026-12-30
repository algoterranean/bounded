import Clock3174
namespace A3182
open PaperI

/-- Physical fixed solver satisfies each structural upper bound (same
query, same actual elapsed). A bad frame escapes every bound at once. -/
theorem first_simultaneous_escape {Q I : Type} (qs : List Q)
    (b t : Q→Nat) (width : Q→I→Nat) (C K d : Nat) (hC:C≤d)
    (hb:∀ q,1≤b q) (ht:∀ q,1≤t q)
    (cost:∀ q i,t q≤(b q)^C*2^(K*width q i))
    (bad:∃ q∈qs,(b q)^d<t q) :
    ∃ pre q rest,qs=pre++q::rest ∧
      (∀ x∈pre,∃ w,Native.checkPackedClock (b x) (t x) d w=true) ∧
      ∀ i,(b q)^(d-C)<2^(K*width q i) := by
  have hbad:∃ q∈qs,¬t q≤(b q)^d := by
    obtain ⟨q,hq,htq⟩:=bad
    exact ⟨q,hq,by omega⟩
  obtain ⟨p,q,s,he,hp,hq⟩:=A3174.first_failure (fun x=>t x≤(b x)^d) qs hbad
  refine ⟨p,q,s,he,?_,?_⟩
  · intro x hx
    exact Native.packedClock_exists (hb x) (ht x) (hp x hx)
  · intro i
    exact A3166.failed_clock_width _ _ _ _ _ hC (cost q i) (by omega)

/-- Maximum selected minimum of structural costs over a paid list of
components. This can be strictly below min of componentwise maxima. -/
def maxCost {V : Type} (cost : V→Nat) : List V→Nat
  | []=>0
  | v::vs=>max (cost v) (maxCost cost vs)

theorem max_attained {V : Type} (cost : V→Nat) (vs : List V) (B : Nat)
    (h:B<maxCost cost vs) : ∃ v∈vs,B<cost v := by
  induction vs with
  | nil=>simp [maxCost] at h
  | cons v vs ih =>
    by_cases hv:B<cost v
    · exact ⟨v,by simp,hv⟩
    · have hh : B<maxCost cost vs:=by
        change B<max (cost v) (maxCost cost vs) at h
        omega
      obtain ⟨u,hu,hb⟩:=ih hh
      exact ⟨u,by simp [hu],hb⟩

def minCost {I V : Type} (cost : V→I→Nat) (v : V) (i : I) :
    List I→Nat
  | []=>cost v i
  | j::js=>min (cost v j) (minCost cost v i js)

theorem min_le_all {I V : Type} (cost : V→I→Nat) (v : V) (i : I)
    (js : List I) (j : I) (h:j∈i::js) : minCost cost v i js≤cost v j := by
  induction js with
  | nil =>
    have e:j=i:=by simpa using h
    subst j;exact Nat.le_refl _
  | cons a as ih =>
    rcases List.mem_cons.mp h with e|hm
    · subst j
      exact Nat.le_trans (Nat.min_le_right _ _) (ih (by simp))
    · rcases List.mem_cons.mp hm with e|hm'
      · subst j;exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih (by simp [hm']))

/-- A genuine high componentwise hybrid cost means ONE component is
large for all constituent solvers, not a different component for each. -/
theorem one_component_all_large {I V : Type} (cost : V→I→Nat)
    (vs : List V) (i : I) (js : List I) (B : Nat)
    (h:B<maxCost (fun v=>minCost cost v i js) vs) :
    ∃ v∈vs,∀ j∈i::js,B<cost v j := by
  obtain ⟨v,hv,hh⟩:=max_attained _ vs B h
  exact ⟨v,hv,fun j hj=>Nat.lt_of_lt_of_le hh (min_le_all cost v i js j hj)⟩

/-- Powered form avoiding logarithm convention. If the selected hybrid
structural budget fails, the SAME component exceeds every budget. -/
theorem one_component_escape {I V : Type} (cost : V→I→Nat)
    (vs : List V) (i : I) (js : List I) (b C d K : Nat) (hb:1≤b)
    (h:b^(d-C)<2^(K*maxCost (fun v=>minCost cost v i js) vs)) :
    ∃ v∈vs,∀ j∈i::js,b^(d-C)<2^(K*cost v j) := by
  induction vs with
  | nil =>
    have he:b^(d-C)<1:=by simpa [maxCost] using h
    have hp:1≤b^(d-C):=Nat.one_le_pow _ _ (by omega)
    omega
  | cons v vs ih =>
    by_cases hv:b^(d-C)<2^(K*minCost cost v i js)
    · refine ⟨v,by simp,?_⟩
      intro j hj
      have hh:=Nat.mul_le_mul_left K (min_le_all cost v i js j hj)
      exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hh)
    · have hh:b^(d-C)<2^(K*maxCost (fun v=>minCost cost v i js) vs):=by
        change b^(d-C)<2^(K*max (minCost cost v i js) (maxCost (fun v=>minCost cost v i js) vs)) at h
        cases Nat.le_total (minCost cost v i js) (maxCost (fun v=>minCost cost v i js) vs) with
        | inl hle=>simpa [Nat.max_eq_right hle] using h
        | inr hle=>rw [Nat.max_eq_left hle] at h;exact False.elim (hv h)
      obtain ⟨u,hu,hb⟩:=ih hh
      exact ⟨u,by simp [hu],hb⟩

theorem hybrid_le_fixed {I V : Type} (cost : V→I→Nat)
    (vs : List V) (i : I) (js : List I) (j : I) (hj:j∈i::js) :
    maxCost (fun v=>minCost cost v i js) vs≤maxCost (fun v=>cost v j) vs := by
  induction vs with
  | nil=>exact Nat.le_refl 0
  | cons v vs ih =>
    have hl:=min_le_all cost v i js j hj
    unfold maxCost
    omega

/-- The actual old canonical clock failure needs one residual component
where every member's computed cost exceeds the same physical budget. -/
theorem first_component_escape {Q I V : Type} (qs : List Q)
    (b t : Q→Nat) (components : Q→List V) (cost : V→I→Nat)
    (i : I) (js : List I) (C K d : Nat) (hC:C≤d)
    (hb:∀ q,1≤b q) (ht:∀ q,1≤t q)
    (bound:∀ q,t q≤(b q)^C*2^(K*maxCost (fun v=>minCost cost v i js) (components q)))
    (bad:∃ q∈qs,(b q)^d<t q) :
    ∃ pre q rest,qs=pre++q::rest ∧
      (∀ x∈pre,∃ w,Native.checkPackedClock (b x) (t x) d w=true) ∧
      ∃ v∈components q,∀ j∈i::js,(b q)^(d-C)<2^(K*cost v j) := by
  obtain ⟨p,q,s,he,hp,hh⟩:=A3174.first_wide_clock qs b t
    (fun q=>maxCost (fun v=>minCost cost v i js) (components q)) C K d hC hb ht bound bad
  exact ⟨p,q,s,he,hp,one_component_escape cost (components q) i js (b q) C d K (hb q) hh⟩

#print axioms first_simultaneous_escape
#print axioms max_attained
#print axioms min_le_all
#print axioms one_component_all_large
#print axioms one_component_escape
#print axioms hybrid_le_fixed
#print axioms first_component_escape
end A3182
