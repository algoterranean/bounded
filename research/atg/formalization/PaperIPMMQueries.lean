import PaperIPMMRestriction
import PaperIHardPathPortfolio

/-! Actual vertex-direction decision trees over full matching promise.
A query names one adjacent matching and a vertex; the response discloses
the unique forward or backward partner. A height bound smaller than k
cannot determine even one fixed-endpoint PMM predicate. -/
namespace PaperI.PMM
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {N k : Nat}

def frame (G : Graph N k) : Nat→Equiv.Perm (Fin N)
  | 0=>Equiv.refl _
  | j+1=>(frame G j).trans (if h:j<k then G ⟨j,h⟩ else Equiv.refl _)

theorem frame_step (G : Graph N k) (j : Fin k) :
    frame G (j.val+1)=(frame G j.val).trans (G j) := by
  simp [frame,j.isLt]

def Endpoint (G : Graph N k) (a b : Fin N) : Prop := frame G k a=b

inductive QueryTree (N k : Nat) where
  | leaf : Bool→QueryTree N k
  | forward : Fin k→Fin N→(Fin N→QueryTree N k)→QueryTree N k
  | backward : Fin k→Fin N→(Fin N→QueryTree N k)→QueryTree N k

def evaluate (G : Graph N k) : QueryTree N k→Bool
  | .leaf b=>b
  | .forward j v f=>evaluate G (f (G j v))
  | .backward j v f=>evaluate G (f ((G j).symm v))

def usedLayers (G : Graph N k) : QueryTree N k→Finset (Fin k)
  | .leaf _=>∅
  | .forward j v f=>insert j (usedLayers G (f (G j v)))
  | .backward j v f=>insert j (usedLayers G (f ((G j).symm v)))

def HeightLE : Nat→QueryTree N k→Prop
  | _,.leaf _=>True
  | 0,_=>False
  | d+1,.forward _ _ f | d+1,.backward _ _ f=>∀ v,HeightLE d (f v)

theorem usedLayers_bound (G : Graph N k) (T : QueryTree N k) (d : Nat) (h : HeightLE d T) :
    (usedLayers G T).card≤d := by
  induction T generalizing d with
  | leaf b=>simp [usedLayers]
  | forward j v f ih=>
    cases d with
    | zero=>contradiction
    | succ d=>
      have hh:=ih (G j v) d (h _)
      exact (Finset.card_insert_le _ _).trans (by omega)
  | backward j v f ih=>
    cases d with
    | zero=>contradiction
    | succ d=>
      have hh:=ih ((G j).symm v) d (h _)
      exact (Finset.card_insert_le _ _).trans (by omega)

theorem evaluation_agree (G H : Graph N k) (T : QueryTree N k)
    (h : ∀ j∈usedLayers G T,G j=H j) : evaluate G T=evaluate H T := by
  induction T with
  | leaf b=>rfl
  | forward j v f ih=>
    have he := h j (by simp [usedLayers])
    simp only [evaluate,←he]
    exact ih _ (fun z hz=>h z (by simp [usedLayers,hz]))
  | backward j v f ih=>
    have he := h j (by simp [usedLayers])
    simp only [evaluate,←he]
    exact ih _ (fun z hz=>h z (by simp [usedLayers,hz]))

def changeLayer (G : Graph N k) (j : Fin k) (P : Equiv.Perm (Fin N)) : Graph N k :=
  fun i=>if i=j then P else G i

theorem change_other (G : Graph N k) (j : Fin k) (P : Equiv.Perm (Fin N)) (i : Fin k) (h : i≠j) :
    changeLayer G j P i=G i := by simp [changeLayer,h]

theorem change_same (G : Graph N k) (j : Fin k) (P : Equiv.Perm (Fin N)) : changeLayer G j P j=P := by simp [changeLayer]

theorem frame_before_change (G : Graph N k) (j : Fin k) (P : Equiv.Perm (Fin N))
    (i : Nat) (hi : i≤j.val) : frame (changeLayer G j P) i=frame G i := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    have hk : i<k := by omega
    rw [←show (⟨i,hk⟩ : Fin k).val=i by rfl]
    rw [frame_step,frame_step,ih (by omega),change_other]
    intro he
    have hh : i=j.val := congrArg Fin.val he
    omega

theorem frame_after_change_ne (G : Graph N k) (j : Fin k) (P : Equiv.Perm (Fin N))
    (a : Fin N) (hdiff : P (frame G j.val a) ≠ G j (frame G j.val a))
    (i : Nat) (hi : j.val < i) (hk : i ≤ k) :
    frame (changeLayer G j P) i a≠frame G i a := by
  induction i with
  | zero=>omega
  | succ i ih=>
    have hik : i<k := by omega
    rw [←show (⟨i,hik⟩ : Fin k).val=i by rfl]
    rw [frame_step,frame_step]
    by_cases he:i=j.val
    · subst i
      rw [frame_before_change _ _ _ _ le_rfl]
      change changeLayer G j P j (frame G j.val a)≠_
      rw [change_same];exact hdiff
    · have hne : (⟨i,hik⟩ : Fin k)≠j := fun hh=>he (congrArg Fin.val hh)
      change changeLayer G j P ⟨i,hik⟩ (frame (changeLayer G j P) i a)≠G ⟨i,hik⟩ (frame G i a)
      rw [change_other _ _ _ _ hne]
      exact fun h=>ih (by omega) (by omega) ((G ⟨i,hik⟩).injective h)

/-- No queries in the selected matching layer. Swapping the images of
its source-path edge and a second edge changes the actual endpoint,
while every queried answer (in either direction) is preserved. -/
theorem missedLayer_obstruction (G : Graph N k) (T : QueryTree N k) (a b : Fin N)
    (hN : 2≤N) (hconn : Endpoint G a b) (j : Fin k) (hj : j∉usedLayers G T) :
    ∃ H : Graph N k,evaluate H T=evaluate G T ∧ ¬Endpoint H a b := by
  let z:=G j (frame G j.val a)
  let w:Fin N:=⟨if z.val=0 then 1 else 0,by split <;> omega⟩
  have hzw : w≠z := by
    intro he
    have hh:=congrArg Fin.val he
    change (if z.val=0 then 1 else 0)=z.val at hh
    split at hh <;> omega
  let P:=(G j).trans (Equiv.swap z w)
  let H:=changeLayer G j P
  refine ⟨H,(evaluation_agree G H T (fun i hi=>?_)).symm,?_⟩
  · symm;apply change_other
    intro he;subst i;exact hj hi
  · have hd : P (frame G j.val a)≠G j (frame G j.val a) := by
      change Equiv.swap z w z≠z
      rw [Equiv.swap_apply_left];exact hzw
    have h:=frame_after_change_ne G j P a hd k j.isLt le_rfl
    unfold Endpoint at hconn ⊢
    rw [←hconn]
    exact h

theorem endpoint_height_lower (G : Graph N k) (T : QueryTree N k) (a b : Fin N)
    (hN : 2≤N) (hconn : Endpoint G a b) (d : Nat) (hd : d<k) (hT : HeightLE d T) :
    ¬∀ H : Graph N k,evaluate H T=true↔Endpoint H a b := by
  intro h
  have hcard := usedLayers_bound G T d hT
  have hj : ∃ j : Fin k,j∉usedLayers G T := by
    by_contra! he
    have hu : usedLayers G T=Finset.univ := Finset.eq_univ_of_forall he
    rw [hu,Finset.card_univ,Fintype.card_fin] at hcard
    omega
  obtain ⟨j,hj⟩:=hj
  obtain ⟨H,hval,hnot⟩:=missedLayer_obstruction G T a b hN hconn j hj
  exact hnot ((h H).mp (hval.trans ((h G).mpr hconn)))

#print axioms frame_step
#print axioms usedLayers_bound
#print axioms evaluation_agree
#print axioms change_other
#print axioms change_same
#print axioms frame_before_change
#print axioms frame_after_change_ne
#print axioms missedLayer_obstruction
#print axioms endpoint_height_lower
end
end PaperI.PMM
