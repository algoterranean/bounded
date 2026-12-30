import Adaptive2636
namespace ATG.G2644
open ATG.G2636
open ATG.G2636
variable {X U Z : Type}
def firstC (c : X→U→Bool) (x : X) : List U→Option U
  | [] => none
  | u::us => if c x u then firstC c x us else some u
theorem firstC_some (c : X→U→Bool) (x : X) (Us : List U) (u : U)
    (h : firstC c x Us=some u) : u∈Us ∧ c x u=false := by
  induction Us with
  | nil => simp [firstC] at h
  | cons a t ih =>
    cases ha:c x a
    · simp [firstC,ha] at h
      subst u
      exact ⟨by simp,ha⟩
    · simp [firstC,ha] at h
      obtain ⟨hm,hf⟩:=ih h
      exact ⟨by simp [hm],hf⟩
theorem firstC_none (c : X→U→Bool) (x : X) (Us : List U)
    (h : firstC c x Us=none) : ∀ u∈Us,c x u=true := by
  induction Us with
  | nil => simp
  | cons a t ih =>
    cases ha:c x a
    · simp [firstC,ha] at h
    · simp [firstC,ha] at h
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · exact ha
      · exact ih h _ hm

inductive Outcome (X U Z : Type) where
  | found (z : Z)
  | demand (history : List (Reply U Z)) (x : X)
  | exhausted (history : List (Reply U Z))
/-- C-only deterministic simulation, never assumes D-side failure from
lack of a C-side reply. The first no-C-counterexample event is retained. -/
def run (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U) :
    Nat→List (Reply U Z)→Outcome X U Z
  | 0,h => .exhausted h
  | q+1,h => match S h with
      | .ex x u z => if successB c W (.ex x u z) then .found z
          else run S c W dummy Us q (h++[dummy])
      | .univ x => match firstC c x Us with
          | none => .demand h x
          | some u => run S c W dummy Us q (h++[(u,dummy.2)])
def outcomeSpec (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (Us : List U) (q : Nat)
    (h : List (Reply U Z)) : Outcome X U Z→Prop
  | .found z => W z=true
  | .demand h' x => Legal S c W h' ∧ S h'=.univ x ∧
      (∀ u∈Us,c x u=true) ∧ h'.length<h.length+q
  | .exhausted h' => Legal S c W h' ∧ h'.length=h.length+q

theorem run_spec (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U)
    (q : Nat) (h : List (Reply U Z)) (hl : Legal S c W h) :
    outcomeSpec S c W Us q h (run S c W dummy Us q h) := by
  induction q generalizing h with
  | zero => simpa [run,outcomeSpec] using hl
  | succ q ih =>
    simp only [run]
    cases he : S h with
    | ex x u z =>
      simp only
      by_cases hs : successB c W (.ex x u z)=true
      · rw [if_pos hs]
        exact ((successB_exact c W _).mp hs).2
      · rw [if_neg hs]
        have hr : refutes c W (S h) dummy := by
          rw [he]
          intro hh
          exact hs ((successB_exact c W _).mpr hh)
        have hi := ih (h++[dummy]) (.step hl hr)
        cases ho:run S c W dummy Us q (h++[dummy]) <;> simp_all [outcomeSpec] <;> omega
    | univ x =>
      simp only
      cases hf:firstC c x Us with
      | none =>
        simp only
        exact ⟨hl,he,firstC_none c x Us hf,by omega⟩
      | some u =>
        simp only
        have hfalse: c x u=false := (firstC_some c x Us u hf).2
        have hr : refutes c W (S h) (u,dummy.2) := by rw [he];exact Or.inl hfalse
        have hi := ih (h++[(u,dummy.2)]) (.step hl hr)
        cases ho:run S c W dummy Us q (h++[(u,dummy.2)]) <;> simp_all [outcomeSpec] <;> omega
theorem no_exhaustion (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U) (q : Nat)
    (wins : ∀ h, Legal S c W h → h.length<q) :
    match run S c W dummy Us q [] with
    | .exhausted _ => False
    | _ => True := by
  have hs:=run_spec S c W dummy Us q [] .nil
  cases h:run S c W dummy Us q [] with
  | found | demand => trivial
  | exhausted h' =>
    rw [h] at hs
    have hlt:=wins h' hs.1
    have he:h'.length=q:=by simpa [outcomeSpec] using hs.2
    omega
theorem demand_refutes_iff (c : X→U→Bool) (W : Z→Bool) (x : X)
    (h:∀ u,c x u=true) (r : Reply U Z) :
    refutes c W (.univ x) r ↔ W r.2=true := by
  rcases r with ⟨u,z⟩
  simp [refutes,h]
theorem actual_partition (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U) (q : Nat)
    (allU : ∀ u,u∈Us)
    (wins : ∀ h, Legal S c W h → h.length<q) :
    (∃ z,run S c W dummy Us q []=.found z ∧ W z=true) ∨
    (∃ h x,run S c W dummy Us q []=.demand h x ∧ Legal S c W h ∧
       S h=.univ x ∧ (∀ r,refutes c W (.univ x) r ↔ W r.2=true)) := by
  have hs:=run_spec S c W dummy Us q [] .nil
  cases h:run S c W dummy Us q [] with
  | found z =>
    exact Or.inl ⟨z,rfl,by rw [h] at hs;exact hs⟩
  | demand h' x =>
    rw [h] at hs
    exact Or.inr ⟨h',x,rfl,hs.1,hs.2.1,
      fun r=>demand_refutes_iff c W x (fun u=>hs.2.2.1 u (allU u)) r⟩
  | exhausted h' =>
    have he:=no_exhaustion S c W dummy Us q wins
    rw [h] at he
    exact False.elim he
#print axioms firstC_some
#print axioms firstC_none
#print axioms run_spec
#print axioms no_exhaustion
#print axioms demand_refutes_iff
#print axioms actual_partition
end ATG.G2644
namespace ATG.G2644
open ATG.G2636
variable {F X U Z : Type}
def decideWithAdvice (W : Z→Bool) (G : List Z) : Outcome X U Z→Bool
  | .found z => W z
  | .demand _ _ => G.any W
  | .exhausted _ => false
theorem advice_sound (W : Z→Bool) (G : List Z) (out : Outcome X U Z)
    (h : decideWithAdvice W G out=true) : ∃ z,W z=true := by
  cases out with
  | found z => exact ⟨z,h⟩
  | demand h' x =>
    obtain ⟨z,_,hz⟩:=List.any_eq_true.mp h
    exact ⟨z,hz⟩
  | exhausted h' => contradiction
/-- Only actual first-demand rows need a supported D-side reply.
Column generation can be uncomputable; advice consists of original
literal witness words, not the coefficients. -/
theorem advice_complete (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U) (q : Nat)
    (G : List Z) (M : Z→Nat)
    (wins : ∀ h,Legal S c W h→h.length<q)
    (zero : (∀ z∈G,M z=0)→∀ z,M z=0)
    (sound : ∀ z,M z≠0→W z=true)
    (cover : ∀ h x,run S c W dummy Us q []=.demand h x→
       (∃ z,W z=true)→∃ z,M z≠0)
    (hs : ∃ z,W z=true) :
    decideWithAdvice W G (run S c W dummy Us q [])=true := by
  have hp:=run_spec S c W dummy Us q [] .nil
  cases h:run S c W dummy Us q [] with
  | found z =>
    rw [h] at hp
    exact hp
  | demand h' x =>
    have hc:=cover h' x h hs
    by_cases hh:∃ z∈G,M z≠0
    · obtain ⟨z,hG,hM⟩:=hh
      exact List.any_eq_true.mpr ⟨z,hG,sound z hM⟩
    · have hz : ∀ z∈G,M z=0 := by
        intro z hG
        by_cases hM:M z=0
        · exact hM
        · exact False.elim (hh ⟨z,hG,hM⟩)
      obtain ⟨z,hM⟩:=hc
      exact False.elim (hM (zero hz z))
  | exhausted h' =>
    have he:=no_exhaustion S c W dummy Us q wins
    rw [h] at he
    exact False.elim he
#print axioms advice_sound
#print axioms advice_complete
end ATG.G2644
