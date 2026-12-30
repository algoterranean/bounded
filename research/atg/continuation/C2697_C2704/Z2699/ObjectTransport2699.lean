import BinaryPVProof

namespace ObjectTransport2699
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVDefiningAxioms

theorem substTerm_weaken {n : Nat} (s : Term n) : (t : Term n) →
    substTerm (plug s) (weaken t)=t
  | .var j => rfl
  | .app f ts => by
      change Term.app f (fun j => substTerm (plug s) (weaken (ts j))) = _
      congr
      funext j
      exact substTerm_weaken s (ts j)

/-- Actual defining composition equality in the historical object calculus. -/
theorem comp_sub {n m : Nat} (t : Term m) (views : Fin m → Term n)
    (Γ : List (Form n)) :
    Derives Γ (.eq (.app (.compose t) views) (substTerm views t)) := by
  have h : Derives ([] : List (Form m)) (embedOpen (termAxiom t)) :=
    Derives.ax (Ax.term t)
  have v := Derives.sub views h
  apply Derives.weak (Γ:= ([] : List (Form n))) (Δ:=Γ) (by simp)
  exact v

/-- Equality symmetry derived using literal substitution-based equality rule. -/
theorem eq_sym {n : Nat} {Γ : List (Form n)} {a b : Term n}
    (h : Derives Γ (.eq a b)) : Derives Γ (.eq b a) := by
  let p : Form (n+1) := .eq (.var 0) (weaken a)
  have hAA : instanceOf p a = .eq a a := by
    change Form.eq a (substTerm (plug a) (weaken a)) = _
    rw [substTerm_weaken]
  have hBA : instanceOf p b = .eq b a := by
    change Form.eq b (substTerm (plug b) (weaken a)) = _
    rw [substTerm_weaken]
  rw [←hBA]
  apply Derives.eqReplace p a b h
  rw [hAA]
  exact Derives.eqRefl a

theorem eq_trans {n : Nat} {Γ : List (Form n)} {a b c : Term n}
    (h : Derives Γ (.eq a b)) (h' : Derives Γ (.eq b c)) :
    Derives Γ (.eq a c) := by
  let p : Form (n+1) := .eq (weaken a) (.var 0)
  have hAB : instanceOf p b = .eq a b := by
    change Form.eq (substTerm (plug b) (weaken a)) b = _
    rw [substTerm_weaken]
  have hAC : instanceOf p c = .eq a c := by
    change Form.eq (substTerm (plug c) (weaken a)) c = _
    rw [substTerm_weaken]
  rw [←hAC]
  apply Derives.eqReplace p b c h'
  rw [hAB]
  exact h

def mid {n m : Nat} (a b : Fin m → Term n) (k : Nat) (j : Fin m) : Term n :=
  if j.val < k then b j else a j

theorem mid_zero {n m : Nat} (a b : Fin m → Term n) : mid a b 0 = a := by
  funext j; simp [mid]

theorem mid_last {n m : Nat} (a b : Fin m → Term n) : mid a b m = b := by
  funext j; simp [mid,j.isLt]

/-- An actual one-coordinate substitution in the formed source term. -/
theorem mid_step {n m : Nat} (a b : Fin m → Term n) (k : Nat)
    (hk : k<m) (j : Fin m) :
    mid a b (k+1) j = if j = ⟨k,hk⟩ then b j else mid a b k j := by
  by_cases h : j = ⟨k,hk⟩
  · subst j
    simp [mid]
  · have hn : j.val ≠ k := by intro hh; apply h; exact Fin.ext hh
    have he : (j.val<k+1) = (j.val<k) := propext (by omega)
    simp [mid,h,he]

/-- Arbitrarily formed function application is congruent as an actual
derivation, not merely equal on the standard evaluator. -/
theorem app_congr {n m : Nat} {Γ : List (Form n)} (f : Code m)
    (a b : Fin m → Term n)
    (hab : ∀ j, Derives Γ (.eq (a j) (b j))) :
    Derives Γ (.eq (.app f a) (.app f b)) := by
  have h : ∀ k, k≤m → Derives Γ (.eq (.app f a) (.app f (mid a b k))) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [mid_zero]
      exact Derives.eqRefl _
    | succ k ih =>
      intro hk
      have hkm : k < m := by omega
      let i : Fin m := ⟨k,hkm⟩
      let p : Form (n+1) := .eq (weaken (.app f a))
        (.app f (fun j=>if j=i then .var 0 else weaken (mid a b k j)))
      have hpA : instanceOf p (a i) = .eq (.app f a) (.app f (mid a b k)) := by
        change Form.eq (substTerm (plug (a i)) (weaken (.app f a)))
          (.app f (fun j=>substTerm (plug (a i))
            (if j=i then .var 0 else weaken (mid a b k j)))) = _
        rw [substTerm_weaken]
        congr 2
        funext j
        by_cases hj : j=i
        · subst j
          simp [i,mid,substTerm,plug]
        · simp [hj,substTerm_weaken]
      have hpB : instanceOf p (b i) = .eq (.app f a) (.app f (mid a b (k+1))) := by
        change Form.eq (substTerm (plug (b i)) (weaken (.app f a)))
          (.app f (fun j=>substTerm (plug (b i))
            (if j=i then .var 0 else weaken (mid a b k j)))) = _
        rw [substTerm_weaken]
        congr 2
        funext j
        rw [mid_step a b k hkm]
        by_cases hj : j=i
        · subst j
          simp [i,substTerm,plug]
        · simp [i] at hj
          simp [i,hj,substTerm_weaken]
      rw [←hpB]
      apply Derives.eqReplace p (a i) (b i) (hab i)
      rw [hpA]
      exact ih (by omega)
  have hn := h m (Nat.le_refl m)
  rw [mid_last] at hn
  exact hn

/-- Every fixed formed view-factored query is transported in object PV from
proved equality of the actual coordinates. -/
theorem formed_view_congr {n m : Nat} (Γ : List (Form n)) (body : Term m)
    (a b : Fin m→Term n) (hab : ∀ i,Derives Γ (.eq (a i) (b i))) :
    Derives Γ (.eq (.app (.compose body) a) (substTerm b body)) :=
  eq_trans (app_congr (.compose body) a b hab) (comp_sub body b Γ)

/-- Transport any literal receipt predicate, even one with bounded
quantifiers encoded in the ordinary FOL language, along an actual
view-factored query equality. -/
theorem receipt_transport {n m : Nat} {Γ : List (Form n)}
    (body : Term m) (a b : Fin m → Term n)
    (hab : ∀ i, Derives Γ (.eq (a i) (b i))) (p : Form (n+1))
    (h : Derives Γ (instanceOf p (.app (.compose body) a))) :
    Derives Γ (instanceOf p (substTerm b body)) :=
  Derives.eqReplace p _ _ (formed_view_congr Γ body a b hab) h

/-- Both directions use actual equality and object substitution,
not a standard truth or p-equivalence assertion. -/
theorem receipt_transport_back {n m : Nat} {Γ : List (Form n)}
    (body : Term m) (a b : Fin m → Term n)
    (hab : ∀ i, Derives Γ (.eq (a i) (b i))) (p : Form (n+1))
    (h : Derives Γ (instanceOf p (substTerm b body))) :
    Derives Γ (instanceOf p (.app (.compose body) a)) :=
  Derives.eqReplace p _ _ (eq_sym (formed_view_congr Γ body a b hab)) h

/-- Literal finite path guard in the actual historical object language. -/
def allRows {n : Nat} : List (Form n) → Form n
  | [] => .not .falsum
  | r::rs => .and r (allRows rs)
def anyPaths {n : Nat} : List (List (Form n)) → Form n
  | [] => .falsum
  | rs::ps => .or (allRows rs) (anyPaths ps)

theorem allRowsI {n : Nat} {Γ : List (Form n)} (rs : List (Form n))
    (h : ∀ r ∈ rs, Derives Γ r) : Derives Γ (allRows rs) := by
  induction rs with
  | nil => exact Derives.notI (Derives.hyp (by simp))
  | cons r rs ih =>
    exact Derives.andI (h r (by simp)) (ih (fun u hu=>h u (by simp [hu])))

theorem anyPathsI {n : Nat} {Γ : List (Form n)} (ps : List (List (Form n)))
    (rs : List (Form n)) (hr : rs∈ps) (h : ∀ r∈rs, Derives Γ r) :
    Derives Γ (anyPaths ps) := by
  induction ps with
  | nil => simp at hr
  | cons p ps ih =>
    rcases List.mem_cons.mp hr with he|hm
    · subst p
      exact Derives.orL (allRowsI rs h)
    · exact Derives.orR (ih hm)

theorem subst_allRows {n m : Nat} (s : Sub n m) (rs : List (Form n)) :
    subst s (allRows rs)=allRows (rs.map (subst s)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [subst,allRows,ih]

theorem subst_anyPaths {n m : Nat} (s : Sub n m) (ps : List (List (Form n))) :
    subst s (anyPaths ps)=anyPaths (ps.map (List.map (subst s))) := by
  induction ps with
  | nil => rfl
  | cons r rs ih => simp [subst,anyPaths,subst_allRows,ih]

/-- Assemble an actual object proof of the positive guard from a paid path
and *proved* literal per-row receipt witnesses; no truth oracle is used.
The final existential packs one chosen witness word. -/
theorem packed_path_intro {n : Nat} {Γ : List (Form n)}
    (ps : List (List (Form (n+1)))) (rs : List (Form (n+1))) (t : Term n)
    (hr : rs∈ps) (h : ∀ r∈rs, Derives Γ (instanceOf r t)) :
    Derives Γ (.some (anyPaths ps)) := by
  apply Derives.exI t
  unfold instanceOf
  rw [subst_anyPaths]
  apply anyPathsI _ (rs.map (subst (plug t)))
  · exact List.mem_map.mpr ⟨rs,hr,rfl⟩
  · intro u hu
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hu
    exact h r hr'

theorem allRowsE {n : Nat} {Γ : List (Form n)} (rs : List (Form n))
    (r : Form n) (h : r∈rs) (d : Derives Γ (allRows rs)) : Derives Γ r := by
  induction rs with
  | nil => simp at h
  | cons u rs ih =>
    rcases List.mem_cons.mp h with he|hm
    · subst u
      exact Derives.andL d
    · exact ih hm (Derives.andR d)

theorem appendHyp {n : Nat} {Γ : List (Form n)} {p q : Form n}
    (d : Derives Γ p) : Derives (q::Γ) p :=
  Derives.weak (fun _ hr=>List.mem_cons_of_mem _ hr) d

/-- A proved impossible row per path yields an actual object contradiction
of the path guard, without any EF optimality premise. -/
theorem path_exhaustion {n : Nat} {Γ : List (Form n)} (ps : List (List (Form n)))
    (h : ∀ rs∈ps, ∃ r∈rs, Derives Γ (.not r)) :
    Derives Γ (.not (anyPaths ps)) := by
  induction ps with
  | nil => exact Derives.notI (Derives.hyp (by simp [anyPaths]))
  | cons rs ps ih =>
    have htail := ih (fun p hp=>h p (by simp [hp]))
    obtain ⟨r,hr,hn⟩ := h rs (by simp)
    apply Derives.notI
    apply Derives.orE (p:=allRows rs) (q:=anyPaths ps)
      (Derives.hyp (by simp [anyPaths]))
    · exact Derives.notE (appendHyp (appendHyp hn))
        (allRowsE rs r hr (Derives.hyp (by simp)))
    · exact Derives.notE (appendHyp (appendHyp htail)) (Derives.hyp (by simp [anyPaths]))

#print axioms substTerm_weaken
#print axioms comp_sub
#print axioms eq_sym
#print axioms eq_trans
#print axioms mid_step
#print axioms app_congr
#print axioms formed_view_congr
#print axioms receipt_transport
#print axioms receipt_transport_back
#print axioms allRowsI
#print axioms anyPathsI
#print axioms packed_path_intro
#print axioms allRowsE
#print axioms path_exhaustion
end ObjectTransport2699
