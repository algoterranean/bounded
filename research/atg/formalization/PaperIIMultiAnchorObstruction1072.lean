import PaperIIMultiAnchor1072
import Mathlib.Data.List.Dedup

namespace ATG.PaperII.MultiAnchor1072
open Set Filter ConeNative
variable {I J : Type} (U : Ultrafilter I) (G : Set (Set I))
    (T : Set (Trans I)) (f : I → Word) (B : J → I → Word)

def family (js : List J) (x : I) : List Word := js.map (fun j => B j x)
def finiteDisj (js : List J) (x : I) : Word := D (family B js x)

def projection (js : List J) (t : Trans I) : Trans I :=
  fun x w => ((extract (family B js x) (t x w)).map Prod.snd).getD []

noncomputable def candidates (js : List J) (l : List (J × Trans I))
    (x : I) (w : Word) : List Word := by
  classical
  exact l.map (fun e => embed (family B js x) (js.idxOf e.1) (e.2 x w))

noncomputable def select (js : List J) (l : List (J × Trans I)) : Trans I :=
  fun x w => firstValid V (finiteDisj B js x) [] (candidates B js l x w)

theorem project_correct (js : List J) (t : Trans I) (x : I) (w : Word)
    (ht : V (finiteDisj B js x) (t x w) = true) :
    ∃ j∈js, V (B j x) (projection B js t x w) = true := by
  obtain ⟨i,b,c,he,hi,hc⟩ := extract_correct (family B js x) (t x w) ht
  have hmap : js[i]?.map (fun j => B j x) = some b := by simpa [family] using hi
  cases h : js[i]? with
  | none => simp [h] at hmap
  | some j =>
    have hj : j ∈ js := List.mem_iff_getElem?.mpr ⟨i,h⟩
    have hb : B j x = b := by simpa [h] using hmap
    exact ⟨j,hj,by simpa [projection,he,hb] using hc⟩

theorem select_correct (js : List J) (l : List (J × Trans I)) (x : I) (w : Word)
    (h : ∃ e∈l,e.1 ∈ js ∧ V (B e.1 x) (e.2 x w) = true) :
    V (finiteDisj B js x) (select B js l x w) = true := by
  classical
  obtain ⟨e,he,hj,hv⟩ := h
  have hs : (family B js x)[js.idxOf e.1]? = some (B e.1 x) := by
    simp [family,List.getElem?_idxOf hj]
  unfold select
  apply firstValid_verifies
  refine ⟨embed (family B js x) (js.idxOf e.1) (e.2 x w),?_,?_⟩
  · unfold candidates
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  · exact embed_correct _ _ _ _ hs hv

structure FiniteFPClosure : Prop where
  project : ∀ js t, t ∈ T → projection B js t ∈ T
  select : ∀ js l, Tests T l → select B js l ∈ T

def finiteReduction : Prop :=
  ∃ js : List J, js.Nodup ∧ js ≠ [] ∧ Extension.reduction U G T f (finiteDisj B js)

theorem reduction_obstructs (cl : FiniteFPClosure T B)
    (h : finiteReduction U G T f B) : ¬ consistent U G T f B := by
  rintro hc
  obtain ⟨js,_,_,s,hs,t,ht,hred⟩ := h
  let l : List (J × Trans I) := js.map (fun j => (j,projection B js t))
  have hl : Tests T l := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact cl.project js t ht
  obtain ⟨p,hp⟩ := hc s hs l hl
  obtain ⟨j,hj,hv⟩ := project_correct B js t p.1 p.2 (hred p.1 p.2 hp.1 hp.2.1)
  have hfail := hp.2.2 (j,projection B js t) (List.mem_map.mpr ⟨j,hj,rfl⟩)
  exact Bool.noConfusion (hv.symm.trans hfail)

theorem obstruction_reduces [Nonempty J] (cl : FiniteFPClosure T B)
    (hn : ¬ consistent U G T f B) : finiteReduction U G T f B := by
  classical
  unfold consistent at hn
  push_neg at hn
  obtain ⟨s,hs,l,hl,hbad⟩ := hn
  let j0 : J := Classical.choice ‹Nonempty J›
  let js := (j0 :: l.map Prod.fst).dedup
  have hj0 : j0 ∈ js := List.mem_dedup.mpr (by simp)
  have hjs : js ≠ [] := List.ne_nil_of_mem hj0
  have hnjs : js.Nodup := List.nodup_dedup _
  refine ⟨js,hnjs,hjs,s,hs,select B js l,cl.select js l hl,?_⟩
  intro x w hx hw
  apply select_correct
  by_contra hnone
  have hp : (x,w) ∈ slice f B s l := by
    refine ⟨hx,hw,?_⟩
    intro e he
    have hem : e.1 ∈ js := List.mem_dedup.mpr (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨e,he,rfl⟩))
    cases hv : V (B e.1 x) (e.2 x w)
    · rfl
    · exact False.elim (hnone ⟨e,he,hem,hv⟩)
  rw [hbad] at hp
  exact hp

theorem protected_family_extension_iff [Nonempty J]
    (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G)
    (cl : FiniteFPClosure T B) :
    (∃ W : Ultrafilter (I × Word),extension U G T f B W) ↔
       ¬finiteReduction U G T f B := by
  rw [extension_iff_consistency U G T f B hg0 hgI]
  exact ⟨fun hc hr=> reduction_obstructs U G T f B cl hr hc,
    fun hn => Classical.byContradiction (fun h => hn (obstruction_reduces U G T f B cl h))⟩

#print axioms project_correct
#print axioms select_correct
#print axioms reduction_obstructs
#print axioms obstruction_reduces
#print axioms protected_family_extension_iff
end ATG.PaperII.MultiAnchor1072
