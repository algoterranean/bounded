import BooleanCubeDistance

namespace ATG.LeadingMonomials
open ATG.BooleanCubeDistance

/-- Actual decidable equality on finite tag masks. -/
instance cubeEq (n : Nat) : DecidableEq (Cube n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    letI : DecidableEq (Cube n) := cubeEq n
    inferInstanceAs (DecidableEq (Bool×Cube n))

/-- A squarefree monomial is true on its own support. -/
theorem monomial_self (n : Nat) (m : Cube n) : monomialEval n m m=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [monomialEval,ih m.2]
    cases h : m.1 <;> decide

/-- If monomial a is true at support b, its selected-variable count
cannot exceed b's count. Equal size in this subset relation forces
identical support. -/
theorem subset_degree (n : Nat) (a b : Cube n) (h : monomialEval n a b=true) :
    maskDegree n a≤maskDegree n b := by
  induction n with
  | zero => simp [maskDegree]
  | succ n ih =>
    have ht : monomialEval n a.2 b.2=true := by
      exact (Bool.and_eq_true_iff.mp h).2
    have hd := ih a.2 b.2 ht
    cases ha : a.1 <;> cases hb : b.1 <;>
      simp [maskDegree,monomialEval,ha,hb] at h ⊢ <;> omega

theorem subset_equal_degree (n : Nat) (a b : Cube n)
    (h : monomialEval n a b=true)
    (size : maskDegree n a=maskDegree n b) : a=b := by
  induction n with
  | zero => cases a; cases b; rfl
  | succ n ih =>
    have ht : monomialEval n a.2 b.2=true := (Bool.and_eq_true_iff.mp h).2
    have hd := subset_degree n a.2 b.2 ht
    have hhead : a.1=b.1 := by
      cases ha : a.1 <;> cases hb : b.1 <;>
        simp [maskDegree,monomialEval,ha,hb] at h size ⊢ <;> omega
    have htail : maskDegree n a.2=maskDegree n b.2 := by
      simp only [maskDegree,hhead] at size
      omega
    exact Prod.ext hhead (ih _ _ ht htail)

/-- Fold of actual monomial evaluations over a list of terms, exactly
the squarefree polynomial's XOR evaluator from Z529. -/
theorem terms_append (n : Nat) (xs ys : List (Cube n)) (v : Cube n) :
    termsEval n (xs++ys) v=(termsEval n xs v ^^ termsEval n ys v) := by
  induction xs with
  | nil => simp [termsEval]
  | cons a xs ih => simp [termsEval,ih,Bool.xor_assoc]

/-- If each listed monomial is false at a chosen support, their
actual XOR evaluation is false. -/
theorem terms_allfalse (n : Nat) (xs : List (Cube n)) (v : Cube n)
    (h : ∀ a, a∈xs→monomialEval n a v=false) :
    termsEval n xs v=false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [termsEval,h a (by simp),ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Pick a minimum-length support from the actual finite term list. -/
theorem minimum_member (n : Nat) (xs : List (Cube n)) (ne : xs≠[]) :
    ∃ a, a∈xs ∧ ∀ b, b∈xs→maskDegree n a≤maskDegree n b := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨a,by simp,fun b hb => by simp at hb; simp [hb]⟩
    | cons c xs =>
      obtain ⟨p,hp,hmin⟩ := ih (by simp)
      by_cases h : maskDegree n a≤maskDegree n p
      · refine ⟨a,by simp,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with he|he
        · simp [he]
        · exact Nat.le_trans h (hmin b he)
      · have h' : maskDegree n p≤maskDegree n a := by omega
        refine ⟨p,List.mem_cons_of_mem _ hp,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with he|he
        · simpa [he] using h'
        · exact hmin b he

/-- A nonempty distinct list of actual squarefree supports is a
nonzero XOR polynomial: evaluate on a smallest support. No other
listed support can be contained in it, by equal-size subset equality. -/
theorem distinct_monomials_nonzero (n : Nat) (xs : List (Cube n))
    (nd : xs.Nodup) (ne : xs≠[]) :
    ∃ v, termsEval n xs v=true := by
  obtain ⟨a,ha,hmin⟩ := minimum_member n xs ne
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem ha
  have hnd := List.nodup_append.mp nd
  have hnotpost := (List.nodup_cons.mp hnd.2.1).1
  have hnotpre : a∉pre := fun hap => hnd.2.2 a hap a (by simp) rfl
  have hfalse (b : Cube n) (hb : b∈pre++a::post) (hne : b≠a) :
      monomialEval n b a=false := by
    cases h : monomialEval n b a
    · rfl
    · have hle := subset_degree n b a h
      have hge := hmin b hb
      exact False.elim (hne (subset_equal_degree n b a h (by omega)))
  have hp := terms_allfalse n pre a (fun b hb => hfalse b
    (List.mem_append.mpr (Or.inl hb)) (fun he => hnotpre (he ▸ hb)))
  have hq := terms_allfalse n post a (fun b hb => hfalse b
    (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hb)))
    (fun he => hnotpost (he ▸ hb)))
  refine ⟨a,?_⟩
  rw [terms_append,hp,termsEval,monomial_self,hq]
  rfl

/-- Cancel pairs of identical supports, retaining only odd
multiplicities. This is actual finite XOR normalization, not a
polynomial uniqueness assumption. -/
def oddNormalize {A : Type} [DecidableEq A] : List A→List A
  | [] => []
  | a::xs =>
    let rest := oddNormalize xs
    if a∈rest then rest.erase a else a::rest

theorem oddNormalize_nodup {A : Type} [DecidableEq A] (xs : List A) :
    (oddNormalize xs).Nodup := by
  induction xs with
  | nil => simp [oddNormalize]
  | cons a xs ih =>
    by_cases h : a∈oddNormalize xs
    · rw [oddNormalize,if_pos h]
      exact ih.erase a
    · rw [oddNormalize,if_neg h]
      exact List.nodup_cons.mpr ⟨h,ih⟩

theorem oddNormalize_subset {A : Type} [DecidableEq A] (xs : List A) :
    ∀ a, a∈oddNormalize xs→a∈xs := by
  induction xs with
  | nil => simp [oddNormalize]
  | cons a xs ih =>
    intro b hb
    by_cases h : a∈oddNormalize xs
    · rw [oddNormalize,if_pos h] at hb
      exact List.mem_cons_of_mem a (ih b (List.mem_of_mem_erase hb))
    · rw [oddNormalize,if_neg h] at hb
      rcases List.mem_cons.mp hb with he|he
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem a (ih b he)

/-- If a term occurs exactly once, XOR normalization retains it. -/
theorem oddNormalize_once {A : Type} [DecidableEq A] (xs : List A) (a : A)
    (once : xs.count a=1) : a∈oddNormalize xs := by
  induction xs with
  | nil => simp at once
  | cons b xs ih =>
    by_cases he : b=a
    · subst b
      have hz : xs.count a=0 := by
        rw [List.count_cons] at once
        simp at once
        omega
      have hn : a∉xs := List.count_eq_zero.mp hz
      have hn' : a∉oddNormalize xs := fun h => hn (oddNormalize_subset xs a h)
      rw [oddNormalize,if_neg hn']
      simp
    · have hcount : xs.count a=1 := by
        rw [List.count_cons] at once
        simpa [he] using once
      have ha := ih hcount
      by_cases hb : b∈oddNormalize xs
      · rw [oddNormalize,if_pos hb]
        exact (List.mem_erase_of_ne (Ne.symm he)).mpr ha
      · rw [oddNormalize,if_neg hb]
        exact List.mem_cons_of_mem _ ha

theorem terms_erase (n : Nat) (xs : List (Cube n)) (a v : Cube n)
    (ha : a∈xs) :
    termsEval n xs v=(monomialEval n a v ^^ termsEval n (xs.erase a) v) := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    by_cases he : b=a
    · subst b
      rw [List.erase_cons_head]
      rfl
    · have hat : a∈xs := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      have hn : ¬(b==a)=true := by simpa using he
      rw [List.erase_cons_tail hn]
      simp only [termsEval,ih hat]
      cases hb : monomialEval n b v <;> cases hc : monomialEval n a v <;>
        cases hd : termsEval n (xs.erase a) v <;> decide

theorem oddNormalize_eval (n : Nat) (xs : List (Cube n)) (v : Cube n) :
    termsEval n (oddNormalize xs) v=termsEval n xs v := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a∈oddNormalize xs
    · rw [oddNormalize,if_pos h,termsEval,←ih,terms_erase n _ _ _ h]
      exact (xor_cancel _ _).symm
    · rw [oddNormalize,if_neg h]
      simp [termsEval,ih]

/-- Any monomial with exactly one occurrence in a raw XOR polynomial
certifies nonzero function, even when other terms repeat and cancel. -/
theorem once_term_nonzero (n : Nat) (xs : List (Cube n)) (a : Cube n)
    (once : xs.count a=1) : ∃ v, termsEval n xs v=true := by
  have ha := oddNormalize_once xs a once
  have hne := List.ne_nil_of_mem ha
  obtain ⟨v,hv⟩ := distinct_monomials_nonzero n (oddNormalize xs)
    (oddNormalize_nodup xs) hne
  exact ⟨v,(oddNormalize_eval n xs v).symm.trans hv⟩

/-- Each row is an actual squarefree XOR polynomial and a specified
leading support for the supplied total-support rank order. -/
structure Row (n : Nat) where
  terms : List (Cube n)
  lead : Cube n

def validLead {n : Nat} (rank : Cube n→Nat) (r : Row n) : Prop :=
  r.terms.Nodup ∧ r.lead∈r.terms ∧
    ∀ t, t∈r.terms→t≠r.lead→rank t<rank r.lead

theorem lead_bounds {n : Nat} (rank : Cube n→Nat) (r : Row n)
    (h : validLead rank r) (t : Cube n) (ht : t∈r.terms) :
    rank t≤rank r.lead := by
  by_cases he : t=r.lead
  · simp [he]
  · exact Nat.le_of_lt (h.2.2 t ht he)

/-- Pick an actual maximal leading row from a finite nonempty family. -/
theorem max_member {A : Type} (key : A→Nat) (xs : List A) (ne : xs≠[]) :
    ∃ a, a∈xs ∧ ∀ b, b∈xs→key b≤key a := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨a,by simp,fun b hb => by simp at hb; simp [hb]⟩
    | cons c xs =>
      obtain ⟨p,hp,hmax⟩ := ih (by simp)
      by_cases h : key p≤key a
      · refine ⟨a,by simp,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with he|he
        · simp [he]
        · exact Nat.le_trans (hmax b he) h
      · have h' : key a≤key p := by omega
        refine ⟨p,List.mem_cons_of_mem _ hp,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with he|he
        · simpa [he] using h'
        · exact hmax b he

theorem count_once_of_nodup {A : Type} [DecidableEq A] (xs : List A) (a : A)
    (nd : xs.Nodup) (ha : a∈xs) : xs.count a=1 := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp nd
    by_cases he : b=a
    · subst b
      have hz := List.count_eq_zero.mpr hnot
      rw [List.count_cons,hz]
      simp
    · have hm : a∈xs := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      rw [List.count_cons,ih hnd hm]
      simp [he]

/-- The largest leading support of a nonempty family occurs exactly
once in the raw concatenated XOR polynomial. Lower terms may overlap
arbitrarily, and no cancellation assumptions are made about them. -/
theorem maximal_lead_once {n : Nat} (rank : Cube n→Nat) (rows : List (Row n))
    (nonempty : rows≠[])
    (valid : ∀ r, r∈rows→validLead rank r)
    (distinct : (rows.map (fun r => rank r.lead)).Nodup) :
    ∃ a, (rows.flatMap Row.terms).count a=1 := by
  obtain ⟨chosen,hchosen,hmax⟩ := max_member (fun r : Row n => rank r.lead) rows nonempty
  have hc := valid chosen hchosen
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hchosen
  simp only [List.map_append,List.map_cons] at distinct
  obtain ⟨_,hndpost,hcross⟩ := List.nodup_append.mp distinct
  have hnotpost := (List.nodup_cons.mp hndpost).1
  have hnotpre : rank chosen.lead∉pre.map (fun r => rank r.lead) :=
    fun h => hcross _ h _ (by simp) rfl
  have absent (others : List (Row n))
      (inc : ∀ r, r∈others→r∈pre++chosen::post)
      (notrank : rank chosen.lead∉others.map (fun r => rank r.lead)) :
      chosen.lead∉others.flatMap Row.terms := by
    intro h
    obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp h
    have hv := valid r (inc r hr)
    have hl := lead_bounds rank r hv chosen.lead ht
    have hh := hmax r (inc r hr)
    have he : rank r.lead=rank chosen.lead := by omega
    exact notrank (List.mem_map.mpr ⟨r,hr,he⟩)
  have hp := absent pre (fun r hr => List.mem_append.mpr (Or.inl hr)) hnotpre
  have hq := absent post (fun r hr => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hr))) hnotpost
  have h1 := List.count_eq_zero.mpr hp
  have h2 := List.count_eq_zero.mpr hq
  have h3 := count_once_of_nodup chosen.terms chosen.lead hc.1 hc.2.1
  refine ⟨chosen.lead,?_⟩
  rw [List.flatMap_append,List.flatMap_cons,List.count_append,List.count_append,h1,h2,h3]

/-- Every nonempty family of these distinct-leading rows has nonzero
XOR polynomial, by the exact odd-support normalization theorem. -/
theorem leading_family_nonzero {n : Nat} (rank : Cube n→Nat)
    (rows : List (Row n)) (nonempty : rows≠[])
    (valid : ∀ r, r∈rows→validLead rank r)
    (distinct : (rows.map (fun r => rank r.lead)).Nodup) :
    ∃ v, termsEval n (rows.flatMap Row.terms) v=true := by
  obtain ⟨a,ha⟩ := maximal_lead_once rank rows nonempty valid distinct
  exact once_term_nonzero n _ a ha

/-- The actual XOR of supplied row evaluations is the flattened
monomial polynomial; this is the bridge to linear independence. -/
def rowXor {n : Nat} (v : Cube n) : List (Row n)→Bool
  | [] => false
  | r::rest => termsEval n r.terms v ^^ rowXor v rest

theorem rowXor_flatten {n : Nat} (v : Cube n) (rows : List (Row n)) :
    rowXor v rows=termsEval n (rows.flatMap Row.terms) v := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp [rowXor,List.flatMap_cons,terms_append,ih]

/-- Any nonempty subset of a distinct-leading family has a nonzero
XOR evaluation, i.e. exact GF(2) linear independence on the cube.
A sublist represents the selected coefficient-1 rows. -/
theorem leading_independent {n : Nat} (rank : Cube n→Nat)
    (rows selected : List (Row n)) (sub : selected.Sublist rows)
    (nonempty : selected≠[])
    (valid : ∀ r, r∈rows→validLead rank r)
    (distinct : (rows.map (fun r => rank r.lead)).Nodup) :
    ∃ v, rowXor v selected=true := by
  have hnd : (selected.map (fun r => rank r.lead)).Nodup :=
    distinct.sublist (sub.map _)
  obtain ⟨v,hv⟩ := leading_family_nonzero rank selected nonempty
    (fun r hr => valid r (sub.subset hr)) hnd
  exact ⟨v,(rowXor_flatten v selected).trans hv⟩

/-- Distinct leading supports retain linear independence on any
actual retained cube mask with fewer than the low-degree minimum
weight threshold many holes. The degree bound concerns every
actual term in each supplied polynomial row. -/
theorem leading_erasure_independent {n : Nat} (rank : Cube n→Nat)
    (rows selected : List (Row n)) (sub : selected.Sublist rows)
    (nonempty : selected≠[])
    (valid : ∀ r, r∈rows→validLead rank r)
    (distinct : (rows.map (fun r => rank r.lead)).Nodup)
    (b : Nat) (degree : ∀ r, r∈rows→∀ t, t∈r.terms→maskDegree n t≤b)
    (success : Cube n→Bool)
    (holes : ((points n).filter (fun v => !(success v))).length<2^(n-b)) :
    ∃ v, success v=true ∧ rowXor v selected=true := by
  obtain ⟨v,hv⟩ := leading_independent rank rows selected sub nonempty valid distinct
  by_cases h : ∃ v, success v=true ∧ rowXor v selected=true
  · exact h
  · exfalso
    have hzero : ∀ x, success x=true→termsEval n (selected.flatMap Row.terms) x=false := by
      intro x hx
      rw [← rowXor_flatten]
      cases he : rowXor x selected
      · rfl
      · exact False.elim (h ⟨x,hx,he⟩)
    have hb : ∀ t, t∈selected.flatMap Row.terms→maskDegree n t≤b := by
      intro t ht
      obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp ht
      exact degree r (sub.subset hr) t ht
    have hall := moment_erasure n b (selected.flatMap Row.terms) hb success holes hzero
    rw [rowXor_flatten,hall v] at hv
    contradiction

/-- An explicit injective numeric ordering of the actual support
masks, by binary positional encoding. Users may supply another
faithful order if a particular leading-term convention is required. -/
def maskCode : (n : Nat)→Cube n→Nat
  | 0, _ => 0
  | n+1, m => (if m.1 then 1 else 0)+2*maskCode n m.2

theorem maskCode_injective (n : Nat) (a b : Cube n)
    (h : maskCode n a=maskCode n b) : a=b := by
  induction n with
  | zero => cases a; cases b; rfl
  | succ n ih =>
    have he : a.1=b.1 := by
      cases ha : a.1 <;> cases hb : b.1 <;>
        simp [maskCode,ha,hb] at h ⊢ <;> omega
    have ht : maskCode n a.2=maskCode n b.2 := by
      simp only [maskCode,he] at h
      omega
    exact Prod.ext he (ih _ _ ht)

theorem distinct_lead_codes {n : Nat} (rows : List (Row n))
    (distinct : (rows.map Row.lead).Nodup) :
    (rows.map (fun r => maskCode n r.lead)).Nodup := by
  change (rows.map (maskCode n ∘ Row.lead)).Nodup
  rw [← List.map_map]
  apply List.nodup_iff_pairwise_ne.mpr
  rw [List.pairwise_map]
  apply (List.nodup_iff_pairwise_ne.mp distinct).imp
  intro a b hn he
  exact hn (maskCode_injective n a b he)

/-- Explicit order version: distinct actual leading supports, not
an independently assumed list of numeric rank labels, suffice. -/
theorem leading_support_independent {n : Nat}
    (rows selected : List (Row n)) (sub : selected.Sublist rows)
    (nonempty : selected≠[])
    (valid : ∀ r, r∈rows→validLead (maskCode n) r)
    (distinct : (rows.map Row.lead).Nodup) :
    ∃ v, rowXor v selected=true :=
  leading_independent (maskCode n) rows selected sub nonempty valid
    (distinct_lead_codes rows distinct)

end ATG.LeadingMonomials
#print axioms ATG.LeadingMonomials.leading_support_independent
#print axioms ATG.LeadingMonomials.leading_independent
#print axioms ATG.LeadingMonomials.leading_erasure_independent
#print axioms ATG.LeadingMonomials.distinct_monomials_nonzero
#print axioms ATG.LeadingMonomials.once_term_nonzero
