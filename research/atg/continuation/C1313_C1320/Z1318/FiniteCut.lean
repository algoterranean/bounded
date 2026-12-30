import Std
set_option autoImplicit false
namespace Z1318

def expand {State Label : Type} (menu : State → List Label)
    (step : State → Label → State) : Nat → State → List State
  | 0,s => [s]
  | n+1,s => (menu s).flatMap (fun l => expand menu step n (step s l))

def realRun {State Label : Type} (actual : State → Label)
    (step : State → Label → State) : Nat → State → State
  | 0,s => s
  | n+1,s => realRun actual step n (step s (actual s))

-- Even adaptive actual choices are covered: no need to evaluate the
-- real test in the enumerating algorithm.
theorem expand_covers {State Label : Type}
    (menu : State → List Label) (actual : State → Label)
    (step : State → Label → State) (cover : ∀ s, actual s ∈ menu s)
    (n : Nat) (s : State) :
    realRun actual step n s ∈ expand menu step n s := by
  induction n generalizing s with
  | zero => simp [realRun, expand]
  | succ n ih =>
    simp only [realRun, expand, List.mem_flatMap]
    exact ⟨actual s,cover s,ih (step s (actual s))⟩

-- A semantic finite output cut certificate: existence of one feasible
-- label is enough, no algorithm extracting that label assumed.
theorem decoder_covers {Label Value : Type}
    (labels : List Label) (decode : Label → Value) (actual : Value)
    (cert : ∃ l ∈ labels, decode l = actual) :
    actual ∈ labels.map decode := by
  obtain ⟨l,hl,hv⟩ := cert
  rw [← hv]
  exact List.mem_map.mpr ⟨l,hl,rfl⟩

-- Opaque Boolean evaluation is included without knowing its value.
theorem opaque_boolean_covered (b : Bool) : b ∈ [false,true] := by
  cases b <;> simp

-- Virtual predictor need not reproduce a raw hidden record: agreement on
-- observed compact fields and some enumerated labels suffices.
theorem projected_candidate {Obs Label Candidate : Type}
    (eval : Obs → Label → Candidate) (actualObs virtualObs : Obs)
    (actualLabel : Label) (menu : List Label)
    (hobs : actualObs = virtualObs) (hlab : actualLabel ∈ menu) :
    eval actualObs actualLabel ∈ menu.map (eval virtualObs) := by
  rw [hobs]
  exact List.mem_map.mpr ⟨actualLabel,hlab,rfl⟩

-- Exact late candidate is unnecessary: any valid projected candidate
-- would have prevented the actual NO, so no listed valid implies late invalid.
theorem witness_failure_cover {Witness : Type}
    (Val : Witness → Prop) (late : Witness) (cands : List Witness)
    (cover : Val late → ∃ w ∈ cands, Val w)
    (allInvalid : ∀ w ∈ cands, ¬Val w) :
    ¬Val late := by
  intro hv
  obtain ⟨w,hw,hv'⟩ := cover hv
  exact allInvalid w hw hv'

#print axioms expand_covers
#print axioms decoder_covers
#print axioms opaque_boolean_covered
#print axioms projected_candidate
#print axioms witness_failure_cover
end Z1318
