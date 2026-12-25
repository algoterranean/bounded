import PaperIIIActualIntervalCount
import Mathlib.Data.Finset.Dedup

namespace ATG.PaperIIICatalan
open ATGPaperIII
open ATGPaperIII.Intervals

def Minimal (xs : List Interval) (u : Interval) : Prop :=
  u∈xs ∧ ∀ v∈xs, Below v u → v=u

theorem below_trans (u v w : Interval) (h : Below u v) (h' : Below v w) : Below u w := by
  exact ⟨Nat.le_trans h'.1 h.1,Nat.le_trans h.2 h'.2⟩

theorem strictly_below_width {u v : Interval} (h : Below u v) (hne : u≠v) :
    u.r-u.l < v.r-v.l := by
  have hu := u.valid
  have hv := v.valid
  have he : u.l≠v.l ∨ u.r≠v.r := by
    by_contra hn
    push_neg at hn
    apply hne
    cases u; cases v; simp_all
  unfold Below at h
  omega

theorem exists_minimal_below (xs : List Interval) (u : Interval) (hu : u∈xs) :
    ∃ v, Minimal xs v ∧ Below v u := by
  generalize h : u.r-u.l = m
  induction m using Nat.strong_induction_on generalizing u with
  | h m ih =>
    by_cases hm : Minimal xs u
    · exact ⟨u,hm,⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    · have hn : ∃ v, v∈xs ∧ Below v u ∧ v≠u := by
        classical
        by_contra h'
        apply hm
        refine ⟨hu,fun v hv hle => ?_⟩
        by_contra hne
        exact h' ⟨v,hv,hle,hne⟩
      obtain ⟨v,hv,hvu,hne⟩ := hn
      have hlt := strictly_below_width hvu hne
      rw [h] at hlt
      obtain ⟨w,hmw,hwv⟩ := ih _ hlt v hv rfl
      exact ⟨w,hmw,below_trans w v u hwv hvu⟩

noncomputable def reduce (xs : List Interval) : List Interval := by
  classical
  exact (xs.toFinset.filter (Minimal xs)).toList.mergeSort (fun a b => decide (a.l≤b.l))

theorem reduce_mem (xs : List Interval) (u : Interval) :
    u∈reduce xs ↔ Minimal xs u := by
  classical
  simp [reduce,Minimal]

theorem reduce_nodup (xs : List Interval) : (reduce xs).Nodup := by
  classical
  unfold reduce
  rw [(List.mergeSort_perm _ _).nodup_iff]
  exact Finset.nodup_toList _

theorem reduce_antichain (xs : List Interval) :
    (reduce xs).Pairwise (fun u v => ¬ Below u v ∧ ¬ Below v u) := by
  apply (reduce_nodup xs).imp_of_mem
  intro u v hu hv hne
  have hmu := (reduce_mem xs u).1 hu
  have hmv := (reduce_mem xs v).1 hv
  exact ⟨fun huv => hne (hmv.2 u hmu.1 huv),fun hvu => hne (hmu.2 v hmv.1 hvu).symm⟩

theorem reduce_left_sort (xs : List Interval) :
    (reduce xs).Pairwise (fun u v => u.l < v.l) := by
  classical
  have hs : (reduce xs).Pairwise (fun u v => u.l ≤ v.l) := by
    unfold reduce
    simpa using (List.pairwise_mergeSort (le:=fun a b : Interval => decide (a.l≤b.l))
      (by intro a b c h₁ h₂; simp_all; omega) (by intro a b; simp; omega)
      (xs.toFinset.filter (Minimal xs)).toList)
  apply ((List.pairwise_and_iff.2 ⟨hs,reduce_antichain xs⟩)).imp
  intro u v h
  rcases h with ⟨hle,h₁,h₂⟩
  by_contra hlt
  have he : u.l=v.l := by omega
  by_cases hr : u.r≤v.r
  · exact h₁ ⟨by omega,hr⟩
  · exact h₂ ⟨by omega,by omega⟩

noncomputable def reduceToAntichain (n : Nat) (xs : List Interval) (hn : xs ≠ [])
    (hb : ∀ u∈xs,u.r<n) : OrderedAntichain n :=
  ⟨reduce xs,by
    refine ⟨?_,reduce_left_sort xs,reduce_antichain xs,?_⟩
    · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil xs hn
      obtain ⟨v,hv,_⟩ := exists_minimal_below xs u hu
      have hv' := (reduce_mem xs v).2 hv
      intro he; simp [he] at hv'
    · intro u hu
      exact hb u ((reduce_mem xs u).1 hu).1⟩

variable {A S : Type} (T : PointTheory Interval A S)

theorem reduce_common (horder : ∀ u v, T.le u v ↔ Below u v) (xs : List Interval) :
    common T (listSet (reduce xs)) = common T (listSet xs) := by
  apply pred_ext
  intro s
  constructor
  · intro h u hu
    obtain ⟨v,hv,hvu⟩ := exists_minimal_below xs u hu
    exact T.monotone ((horder v u).2 hvu) (h v ((reduce_mem xs v).2 hv))
  · intro h u hu
    exact h u ((reduce_mem xs u).1 hu).1

inductive GenExpr (n : Nat)
  | point : Fin n → GenExpr n
  | meet : GenExpr n → GenExpr n → GenExpr n
  | join : GenExpr n → GenExpr n → GenExpr n

def norms {n : Nat} : GenExpr n → List Interval
  | .point i => [singleton i.val]
  | .meet a b => norms a ++ norms b
  | .join a b => (norms a).flatMap (fun u => (norms b).map (join u))

theorem norms_nonempty {n : Nat} (e : GenExpr n) : norms e ≠ [] := by
  induction e with
  | point i => simp [norms]
  | meet a b ha hb => simp [norms,ha,hb]
  | join a b ha hb =>
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil (norms a) ha
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil (norms b) hb
    have hm : join u v ∈ norms (.join a b) :=
      List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
    intro he; simp [he] at hm

theorem norms_bound {n : Nat} (e : GenExpr n) : ∀ u∈norms e, u.r<n := by
  induction e with
  | point i =>
    intro u hu
    have he : u=singleton i.val := by simpa [norms] using hu
    rw [he]
    exact i.isLt
  | meet a b ha hb =>
    intro u hu
    rcases List.mem_append.1 hu with hu|hu
    · exact ha u hu
    · exact hb u hu
  | join a b ha hb =>
    intro u hu
    obtain ⟨v,hv,hh⟩ := List.mem_flatMap.1 hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hh
    change max v.r w.r < n
    exact max_lt (ha v hv) (hb w hw)

def eval {n : Nat} (J : Pred S → Pred S → Pred S) : GenExpr n → Pred S
  | .point i => T.T (singleton i.val)
  | .meet a b => Meet (eval J a) (eval J b)
  | .join a b => J (eval J a) (eval J b)

variable (J : Pred S → Pred S → Pred S)

theorem eval_norms
    (hJ : ∀ B C : List Interval, B≠[] → C≠[] →
      J (common T (listSet B)) (common T (listSet C)) =
      common T (listSet (B.flatMap (fun u => C.map (join u)))))
    {n : Nat} (e : GenExpr n) : eval T J e = common T (listSet (norms e)) := by
  induction e with
  | point i =>
    apply pred_ext; intro s
    simp [eval,norms,common,listSet]
  | meet a b ha hb =>
    simp only [eval,norms,ha,hb,listSet_append,common_union]
  | join a b ha hb =>
    simp only [eval,norms,ha,hb]
    exact hJ _ _ (norms_nonempty a) (norms_nonempty b)

def intervalExpr (n : Nat) (u : Interval) (hu : u.r<n) : GenExpr n :=
  .join (.point ⟨u.l,lt_of_le_of_lt u.valid hu⟩) (.point ⟨u.r,hu⟩)

theorem intervalExpr_norm (n : Nat) (u : Interval) (hu : u.r<n) :
    norms (intervalExpr n u hu) = [u] := by
  simp [intervalExpr,norms,endpoint_join]

def listExpr (n : Nat) : (xs : List Interval) → xs≠[] →
    (∀ u∈xs,u.r<n) → GenExpr n
  | [a], _, h => intervalExpr n a (h a List.mem_cons_self)
  | a::b::bs, _, h => .meet (intervalExpr n a (h a List.mem_cons_self))
       (listExpr n (b::bs) (by simp) (by intro u hu; exact h u (List.mem_cons_of_mem a hu)))

theorem listExpr_norm (n : Nat) (xs : List Interval) (hn : xs≠[])
    (hb : ∀ u∈xs,u.r<n) : norms (listExpr n xs hn hb) = xs := by
  induction xs with
  | nil => exact False.elim (hn rfl)
  | cons a xs ih =>
    cases xs with
    | nil => simp [listExpr,intervalExpr_norm]
    | cons b bs => simp [listExpr,norms,intervalExpr_norm,ih]

theorem range_eval_eq_characterizedMeets
    (horder : ∀ u v, T.le u v ↔ Below u v)
    (hJ : ∀ B C : List Interval, B≠[] → C≠[] →
      J (common T (listSet B)) (common T (listSet C)) =
      common T (listSet (B.flatMap (fun u => C.map (join u)))))
    (n : Nat) : Set.range (eval T J (n:=n)) = characterizedMeets T n := by
  ext s
  constructor
  · rintro ⟨e,rfl⟩
    let x := reduceToAntichain n (norms e) (norms_nonempty e) (norms_bound e)
    exact ⟨x,(reduce_common T horder _).trans (eval_norms T J hJ e).symm⟩
  · rintro ⟨x,rfl⟩
    let e := listExpr n x.val x.property.1 x.property.2.2.2
    refine ⟨e,?_⟩
    rw [eval_norms T J hJ e]
    change common T (listSet (norms (listExpr n x.val x.property.1 x.property.2.2.2))) = _
    rw [listExpr_norm]
    rfl

noncomputable def finiteGeneratedFintype
    (horder : ∀ u v, T.le u v ↔ Below u v)
    (hJ : ∀ B C : List Interval, B≠[] → C≠[] →
      J (common T (listSet B)) (common T (listSet C)) =
      common T (listSet (B.flatMap (fun u => C.map (join u))))) (n : Nat) :
    Fintype (Set.range (eval T J (n:=n))) :=
  (range_eval_eq_characterizedMeets T J horder hJ n).symm ▸ inferInstanceAs (Fintype (characterizedMeets T n))

theorem finite_generated_Catalan
    (horder : ∀ u v, T.le u v ↔ Below u v)
    (hJ : ∀ B C : List Interval, B≠[] → C≠[] →
      J (common T (listSet B)) (common T (listSet C)) =
      common T (listSet (B.flatMap (fun u => C.map (join u))))) (n : Nat) :
    @Fintype.card _ (finiteGeneratedFintype T J horder hJ n) = catalan (n+1)-1 := by
  letI := finiteGeneratedFintype T J horder hJ n
  let e : (Set.range (eval T J (n:=n))) ≃ characterizedMeets T n :=
    Equiv.setCongr (range_eval_eq_characterizedMeets T J horder hJ n)
  exact (Fintype.card_congr e).trans (cardinality_actual_meets T horder n)

#print axioms exists_minimal_below
#print axioms reduce_common
#print axioms range_eval_eq_characterizedMeets
#print axioms finite_generated_Catalan
end ATG.PaperIIICatalan
