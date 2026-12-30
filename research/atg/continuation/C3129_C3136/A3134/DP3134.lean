import Stages3134
namespace A3134

/-- Exact language of completed staged paths for the supplied abstract
    boundary relation. If relation only overapproximates physical
    histories, this is an overapproximation, not their equality. -/
inductive StagedReach {P X L : Type} (st : Nat→Stage P X L)
    (B : Nat→(P×X)→(P×X)→Prop) (seed : P×X→Prop) : Nat→(P×X)→Prop
  | first {s t} : seed s → Completed (st 0) s t → StagedReach st B seed 0 t
  | next {i s u t} :
      StagedReach st B seed i s → B i s u → Completed (st (i+1)) u t →
      StagedReach st B seed (i+1) t

/-- Exact dynamic programming if seed lists enumerate precisely allowed
    boundary transfers and accepted lists enumerate precisely completed
    local stage runs. No Cartesian independence of physical history
    asserted; that would need exactness of the relation itself. -/
theorem exact_stage_dp {P X L : Type} (st : Nat→Stage P X L)
    (B : Nat→(P×X)→(P×X)→Prop) (seed : P×X→Prop)
    (I A : Nat→List (P×X))
    (init : ∀ s,s∈I 0↔seed s)
    (next : ∀ i u,u∈I (i+1)↔∃ s∈A i,B i s u)
    (stages : ∀ i t,t∈A i↔∃ s∈I i,Completed (st i) s t) :
    ∀ i t,t∈A i↔StagedReach st B seed i t := by
  intro i
  induction i with
  | zero =>
    intro t
    rw [stages]
    constructor
    · rintro ⟨s,hs,hr⟩
      exact StagedReach.first ((init s).mp hs) hr
    · intro h
      cases h with
      | first hs hr=>exact ⟨_,(init _).mpr hs,hr⟩
  | succ i ih =>
    intro t
    rw [stages]
    constructor
    · rintro ⟨u,hu,hr⟩
      obtain ⟨s,hs,hB⟩ := (next i u).mp hu
      exact StagedReach.next ((ih s).mp hs) hB hr
    · intro h
      cases h with
      | next hreach hB hr =>
        exact ⟨_,(next _ _).mpr ⟨_,(ih _).mpr hreach,hB⟩,hr⟩

/-- Two individually certified zero-step controllers do not compose
    if the next seed can be determined by omitted retained information. -/
def localStage : Stage Unit Bool Unit :=
  ⟨fun _ _=>none,fun _ _ _=>none,fun _=>true,fun _=>true,[],[((),false)]⟩

theorem local_certified : Certified localStage := by
  constructor
  · intro p hp; rfl
  · intro s hs a ha t h
    simp [localStage] at ha

theorem missing_boundary_counterexample :
    Certified localStage ∧ Completed localStage ((),false) ((),false) ∧
    Completed localStage ((),true) ((),true) ∧ ((),true) ∉ localStage.states := by
  refine ⟨local_certified, ⟨rfl,[],?_,rfl⟩,⟨rfl,[],?_,rfl⟩,?_⟩
  · simp
  · simp
  · decide

#print axioms exact_stage_dp
#print axioms local_certified
#print axioms missing_boundary_counterexample
end A3134
