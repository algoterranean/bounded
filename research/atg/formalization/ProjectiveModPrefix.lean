import PaperIIIModSyntax
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Literal ordinary homogeneous quadrics encoding the chronological
modular prefix. Works over EVERY field (in particular F₂ and every
characteristic-two extension), even when the modulus q differs from
the field characteristic. The projective point means an actual nonzero
homogeneous representative, not merely ideal nonemptiness. -/
namespace ATG.ProjectiveModPrefix
open BigOperators ATGPaperIIITrace ATGPaperIIIModSyntax
noncomputable section
variable {F : Type*} [Field F]
variable {q r : Nat} {xs : Fin r→Bool}

structure Point (F : Type*) [Field F] (q r : Nat) (xs : Fin r→Bool) where
  t : F
  z : Fin (r+1)→Fin q→F
  nonzero : t≠0 ∨ ∃ i a,z i a≠0
  square : ∀ i a,z i a*z i a=t*z i a
  sum : ∀ i,t*(∑ a,z i a)=t*t
  cross : ∀ i a b,a≠b→z i a*z i b=0
  initial : ∀ a,z ⟨0,by omega⟩ a=if a.val=0 then t else 0
  step : ∀ i a b,b.val≠(a.val+bitNat (xs i))%q → z i.castSucc a*z i.succ b=0

theorem t_ne_zero (P : Point F q r xs) : P.t≠0 := by
  intro ht
  rcases P.nonzero with h|⟨i,a,h⟩
  · exact h ht
  · have hs := P.square i a
    rw [ht,zero_mul] at hs
    exact h (mul_self_eq_zero.mp hs)

theorem entry_zero_or_t (P : Point F q r xs) (i : Fin (r+1)) (a : Fin q) :
    P.z i a=0 ∨ P.z i a=P.t := by
  have h : P.z i a*(P.z i a-P.t)=0 := by
    rw [mul_sub,P.square,mul_comm (P.z i a) P.t,sub_self]
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

theorem row_onehot (P : Point F q r xs) (i : Fin (r+1)) :
    ∃! a : Fin q, P.z i a=P.t := by
  classical
  have ht := t_ne_zero P
  have hsum : (∑ a,P.z i a)=P.t := mul_left_cancel₀ ht (P.sum i)
  have he : ∃ a : Fin q, P.z i a=P.t := by
    by_contra! h
    have hz : ∀ a : Fin q,P.z i a=0 := fun a=>(entry_zero_or_t P i a).resolve_right (h a)
    simp [hz] at hsum
    exact ht hsum.symm
  obtain ⟨a,ha⟩ := he
  refine ⟨a,ha,fun b hb=>?_⟩
  by_contra h
  have hh := P.cross i b a h
  rw [ha,hb] at hh
  exact (mul_ne_zero ht ht) hh

def selected (P : Point F q r xs) (i : Fin (r+1)) : Fin q :=
  Classical.choose (row_onehot P i)

theorem selected_eq (P : Point F q r xs) (i : Fin (r+1)) :
    P.z i (selected P i)=P.t :=
  (Classical.choose_spec (row_onehot P i)).1

theorem selected_exact (P : Point F q r xs) (i : Fin (r+1)) (a : Fin q) :
    P.z i a=if a=selected P i then P.t else 0 := by
  classical
  by_cases h : a=selected P i
  · subst a; simp [selected_eq]
  · have hn : P.z i a≠P.t :=
      fun he=>h ((Classical.choose_spec (row_onehot P i)).2 a he)
    simp [h,(entry_zero_or_t P i a).resolve_right hn]

/-- Recover the actual chronological prefix. Every step is forced by
the forbidden-pair quadrics. -/
def toPrefix (P : Point F q r xs) : Prefix q r xs where
  row := selected P
  init := by
    have he := selected_eq P ⟨0,by omega⟩
    rw [P.initial] at he
    split at he
    · assumption
    · exact False.elim (t_ne_zero P he.symm)
  update := by
    intro i
    by_contra h
    have he := P.step i (selected P i.castSucc) (selected P i.succ) h
    rw [selected_eq,selected_eq] at he
    exact (mul_ne_zero (t_ne_zero P) (t_ne_zero P)) he

/-- Reverse literal construction, for any nonzero scale t. -/
def ofPrefix (P : Prefix q r xs) (t : F) (ht : t≠0) : Point F q r xs := by
  classical
  exact {
    t := t
    z := fun i a=>if a=P.row i then t else 0
    nonzero := Or.inl ht
    square := fun i a=>by split <;> simp
    sum := fun i=>by
      have hs : (∑ a : Fin q,if a=P.row i then t else 0)=t := by
        simpa using (Finset.sum_eq_single_of_mem (f:=fun a : Fin q=>if a=P.row i then t else 0) (P.row i) (Finset.mem_univ _) (fun b _ hb=>by simp [hb]))
      rw [hs]
    cross := fun i a b hab=>by
      by_cases ha:a=P.row i <;> by_cases hb:b=P.row i <;> simp_all
    initial := fun a=>by
      have h : a=P.row (0 : Fin (r+1)) ↔ a.val=0 := by
        rw [←Fin.val_inj]
        exact Iff.of_eq (congrArg (fun z : Nat=>a.val=z) P.init)
      exact if_congr h rfl rfl
    step := fun i a b h=>by
      by_cases ha:a=P.row i.castSucc <;> by_cases hb:b=P.row i.succ <;> simp_all [P.update i]
  }

theorem ofPrefix_entry (P : Prefix q r xs) (t : F) (ht : t≠0)
    (i : Fin (r+1)) (a : Fin q) :
    (ofPrefix P t ht).z i a=if a=P.row i then t else 0 := rfl

theorem of_to_prefix (P : Point F q r xs) (i : Fin (r+1)) (a : Fin q) :
    (ofPrefix (toPrefix P) P.t (t_ne_zero P)).z i a=P.z i a := by
  rw [ofPrefix_entry]
  exact (selected_exact P i a).symm

theorem to_of_prefix (P : Prefix q r xs) (t : F) (ht : t≠0)
    (i : Fin (r+1)) : (toPrefix (ofPrefix P t ht)).row i=P.row i := by
  have h := selected_eq (ofPrefix P t ht) i
  change (ofPrefix P t ht).z _ _=t at h
  rw [ofPrefix_entry] at h
  split at h
  · assumption
  · exact False.elim (ht h.symm)

theorem point_exists_iff : Nonempty (Point F q r xs) ↔ Nonempty (Prefix q r xs) := by
  constructor
  · rintro ⟨P⟩; exact ⟨toPrefix P⟩
  · rintro ⟨P⟩; exact ⟨ofPrefix P 1 one_ne_zero⟩

theorem modLocal_point (q r : Nat) (X Z : List Bool) (h : ModLocal q r X Z) :
    ∃ P : Point F q r (inputBits X r), ∀ i a,
      PaperI.NativeFormula.bitAt Z (i.val*q+a.val) ↔ P.z i a=P.t := by
  classical
  obtain ⟨R,hR⟩ := modLocal_prefix_exact h
  refine ⟨ofPrefix R 1 one_ne_zero,fun i a=>?_⟩
  rw [ofPrefix_entry,hR i a.val a.isLt]
  by_cases he : a=R.row i
  · simp [he,ofPrefix]
  · have hv : (R.row i).val≠a.val := fun h=>he (Fin.ext h.symm)
    simp [he,hv,ofPrefix]


def localResidue (q : Nat) (X : List Bool) : Nat→Nat
  | 0=>0
  | i+1=>(localResidue q X i+bitNat (X.getD i false))%q

def ordinaryPrefix (q r : Nat) (X : List Bool) (hq : 0<q) : Prefix q r (inputBits X r) :=
  ⟨fun i=>⟨localResidue q X i.val,by
    cases i.val with
    | zero => exact hq
    | succ j => exact Nat.mod_lt _ hq⟩,rfl,fun _=>rfl⟩

/-- Standard point existence for every supplied input and positive q.
No large field extension is required. -/
theorem standard_point (q r : Nat) (X : List Bool) (hq : 0<q) :
    Nonempty (Point F q r (inputBits X r)) :=
  point_exists_iff.mpr ⟨ordinaryPrefix q r X hq⟩

/-- Extract an actual one-hot prefix word with exact marker-inclusive
length. -/
theorem point_prefix_word (q r : Nat) (X : List Bool) (hq : 0<q)
    (P : Point F q r (inputBits X r)) :
    ∃ Z : List Bool, ModLocal q r X Z ∧ Z.length=(r+1)*q+1 :=
  ⟨rowWord (toPrefix P),rowWord_good _ hq,rowWord_shape _⟩

#print axioms t_ne_zero
#print axioms entry_zero_or_t
#print axioms row_onehot
#print axioms selected_eq
#print axioms selected_exact
#print axioms toPrefix
#print axioms ofPrefix
#print axioms ofPrefix_entry
#print axioms of_to_prefix
#print axioms to_of_prefix
#print axioms point_exists_iff
#print axioms modLocal_point
#print axioms standard_point
#print axioms point_prefix_word
end
end ATG.ProjectiveModPrefix
