import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.BigOperators

/-! Exact BIP layered perfect-matching promise and restriction fibers.
A restriction specifies the live vertex set in every layer and the
actual fixed complement matching. Every completion has no crossing
edges and independent free permutations within those live sets. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000

abbrev Graph (N k : Nat) := Fin k→Equiv.Perm (Fin N)
abbrev Layer (k : Nat) := Fin (k+1)

/-- A genuine restriction, not independent deletion of edge literals. -/
structure Restriction (N k l : Nat) where
  live : Layer k→Finset (Fin N)
  count : ∀ j,(live j).card=l
  fixed : (j : Fin k)→{v : Fin N // v∉live j.castSucc} ≃ {v : Fin N // v∉live j.succ}

variable {N k l : Nat}

def Free (R : Restriction N k l) (j : Layer k) := {v : Fin N // v∈R.live j}
def Fixed (R : Restriction N k l) (j : Layer k) := {v : Fin N // v∉R.live j}

def FreeGraph (R : Restriction N k l) := (j : Fin k)→Free R j.castSucc ≃ Free R j.succ

def Compatible (G : Graph N k) (R : Restriction N k l) : Prop :=
  ∀ (j : Fin k) (v : Fixed R j.castSucc),G j v.val=(R.fixed j v).val

def Completion (R : Restriction N k l) := {G : Graph N k // Compatible G R}

instance (R : Restriction N k l) (j : Layer k) : Fintype (Free R j) := inferInstanceAs (Fintype {v : Fin N // v∈R.live j})
instance (R : Restriction N k l) (j : Layer k) : Fintype (Fixed R j) := inferInstanceAs (Fintype {v : Fin N // v∉R.live j})
instance (R : Restriction N k l) : Fintype (FreeGraph R) := inferInstanceAs (Fintype ((j : Fin k)→Free R j.castSucc ≃ Free R j.succ))
instance (R : Restriction N k l) : Fintype (Completion R) := by
  classical
  unfold Completion
  infer_instance

theorem free_card (R : Restriction N k l) (j : Layer k) : Fintype.card (Free R j)=l := by
  change Fintype.card {v : Fin N // v∈R.live j}=l
  rw [Fintype.card_coe,R.count]

def splitV (R : Restriction N k l) (j : Layer k) : Free R j ⊕ Fixed R j ≃ Fin N :=
  Equiv.sumCompl (fun v=>v∈R.live j)

def fill (R : Restriction N k l) (P : FreeGraph R) : Graph N k := fun j=>
  ((splitV R j.castSucc).symm.trans (Equiv.sumCongr (P j) (R.fixed j))).trans (splitV R j.succ)

theorem fill_fixed (R : Restriction N k l) (P : FreeGraph R) : Compatible (fill R P) R := by
  intro j v
  unfold fill
  have hv : (splitV R j.castSucc).symm v.val=Sum.inr v := by
    apply (splitV R j.castSucc).injective
    rw [Equiv.apply_symm_apply]
    rfl
  change splitV R j.succ (Equiv.sumCongr (P j) (R.fixed j) ((splitV R j.castSucc).symm v.val))=_
  rw [hv]
  rfl

theorem fill_free (R : Restriction N k l) (P : FreeGraph R) (j : Fin k) (v : Free R j.castSucc) :
    fill R P j v.val=(P j v).val := by
  unfold fill
  have hv : (splitV R j.castSucc).symm v.val=Sum.inl v := by
    apply (splitV R j.castSucc).injective
    rw [Equiv.apply_symm_apply]
    rfl
  change splitV R j.succ (Equiv.sumCongr (P j) (R.fixed j) ((splitV R j.castSucc).symm v.val))=_
  rw [hv]
  rfl

theorem comp_free (R : Restriction N k l) (G : Completion R) (j : Fin k) (v : Free R j.castSucc) :
    G.val j v.val∈R.live j.succ := by
  by_contra hn
  let w : Fixed R j.succ := ⟨G.val j v.val,hn⟩
  let u := (R.fixed j).symm w
  have he:=G.property j u
  rw [Equiv.apply_symm_apply] at he
  have h := (G.val j).injective he
  exact u.property (h ▸ v.property)

theorem comp_free_inv (R : Restriction N k l) (G : Completion R) (j : Fin k) (v : Free R j.succ) :
    (G.val j).symm v.val∈R.live j.castSucc := by
  by_contra hn
  let u : Fixed R j.castSucc := ⟨(G.val j).symm v.val,hn⟩
  have he:=G.property j u
  change G.val j ((G.val j).symm v.val)=_ at he
  rw [Equiv.apply_symm_apply] at he
  exact (R.fixed j u).property (he ▸ v.property)

def freePart (R : Restriction N k l) (G : Completion R) : FreeGraph R := fun j=>
  { toFun := fun v=>⟨G.val j v.val,comp_free R G j v⟩
    invFun := fun v=>⟨(G.val j).symm v.val,comp_free_inv R G j v⟩
    left_inv := fun v=>Subtype.ext (Equiv.symm_apply_apply _ _)
    right_inv := fun v=>Subtype.ext (Equiv.apply_symm_apply _ _) }

/-- Exact bijective, not approximate, free completion parametrization. -/
def completionEquiv (R : Restriction N k l) : FreeGraph R ≃ Completion R where
  toFun P:=⟨fill R P,fill_fixed R P⟩
  invFun G:=freePart R G
  left_inv P:=by
    funext j;apply Equiv.ext;intro v;apply Subtype.ext
    exact fill_free R P j v
  right_inv G:=by
    apply Subtype.ext;funext j;apply Equiv.ext;intro v
    by_cases hv:v∈R.live j.castSucc
    · exact fill_free R (freePart R G) j ⟨v,hv⟩
    · exact (fill_fixed R (freePart R G) j ⟨v,hv⟩).trans (G.property j ⟨v,hv⟩).symm

theorem completion_count (R : Restriction N k l) : Fintype.card (Completion R)=l.factorial^k := by
  rw [←Fintype.card_congr (completionEquiv R)]
  change Fintype.card ((j : Fin k)→Free R j.castSucc ≃ Free R j.succ)=_
  rw [Fintype.card_pi]
  have h (j : Fin k) : Fintype.card (Free R j.castSucc ≃ Free R j.succ)=l.factorial := by
    let e := Fintype.equivOfCardEq (by rw [free_card,free_card] : Fintype.card (Free R j.castSucc)=Fintype.card (Free R j.succ))
    rw [Fintype.card_equiv e,free_card]
  simp [h]

theorem no_crossing (R : Restriction N k l) (G : Completion R) (j : Fin k) (v : Fin N) :
    G.val j v∈R.live j.succ↔v∈R.live j.castSucc := by
  constructor
  · intro h
    have :=comp_free_inv R G j ⟨G.val j v,h⟩
    simpa using this
  · intro h;exact comp_free R G j ⟨v,h⟩

#print axioms free_card
#print axioms fill_fixed
#print axioms fill_free
#print axioms comp_free
#print axioms comp_free_inv
#print axioms completion_count
#print axioms no_crossing
end
end PaperI.PMM
