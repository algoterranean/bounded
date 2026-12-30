import Std
namespace L1926

/-- An old safe checker stays safe when its universal-open safety diagram is
    preserved, and its old accepted history remains available. -/
theorem old_checker {M N : Type} (emb : M → N)
    (AM : M → M → Prop) (AN VN : N → N → Prop)
    (keep : ∀ f c, AM f c → AN (emb f) (emb c))
    (safe : ∀ f c w, AN f c → ¬ VN f w)
    (f c : M) (h : AM f c) :
    AN (emb f) (emb c) ∧ ∀ w, ¬ VN (emb f) w :=
  ⟨keep f c h, fun w => safe _ _ w (keep f c h)⟩

/-- If a Σ1-style predicate is reflected on old elements, induction failures
    in the union reflect to the stage containing the endpoint. -/
theorem pind_reflect {M U : Type} (emb : M → U) (pM : M → Prop)
    (pU : U → Prop) (halfM : M → M) (halfU : U → U)
    (zeroM : M) (zeroU : U)
    (zeroEq : emb zeroM=zeroU)
    (halfEq : ∀ x, emb (halfM x)=halfU (emb x))
    (agree : ∀ x, pM x ↔ pU (emb x))
    (pind : pM zeroM → (∀ x, pM (halfM x) → pM x) → ∀ x, pM x)
    (base : pU zeroU) (step : ∀ x, pU (halfU x) → pU x) (a : M) :
    pU (emb a) := by
  apply (agree a).mp
  apply pind
  · apply (agree zeroM).mpr
    rw [zeroEq]; exact base
  · intro x hx
    apply (agree x).mpr
    apply step
    rw [← halfEq x]
    exact (agree _).mp hx

/-- A fixed checked verifier compiled into an exact guess/verify machine
    transfers completeness and uncapped safety by actual record maps. -/
theorem machine_bridge {F W C R : Type} (Valid : F → W → Prop)
    (Cert : F → C → Prop) (Acc : F → R → Prop)
    (build : F → C → R) (extract : F → R → C)
    (hb : ∀ f c, Cert f c → Acc f (build f c))
    (he : ∀ f r, Acc f r → Cert f (extract f r))
    (hs : ∀ f c w, Cert f c → ¬ Valid f w)
    (hc : ∀ f, (∀ w, ¬ Valid f w) → ∃ c, Cert f c)
    (f : F) : (∀ w, ¬ Valid f w) ↔ ∃ r, Acc f r := by
  constructor
  · intro h
    rcases hc f h with ⟨c,hc⟩
    exact ⟨build f c,hb f c hc⟩
  · intro h w
    rcases h with ⟨r,hr⟩
    exact hs f (extract f r) w (he f r hr)

/-- A functional checker with default tautology retains sound outputs. -/
theorem output_sound {F : Type} (taut : F → Prop) (default f : F)
    (ok : Bool) (hd : taut default)
    (h : ok=true → taut f) : taut (if ok then f else default) := by
  cases hx : ok
  · simp [hd]
  · simp [h hx]

/-- A tower provides each finite old group with a shared safe code, not
    necessarily a single covering code for the whole domain. -/
theorem finite_old_group {I F E : Type} (stage : I → F → Prop)
    (code : I → E) (Complete : E → F → Prop)
    (covers : ∀ i f, stage i f → Complete (code i) f)
    (i : I) (fs : List F) (old : ∀ f, f ∈ fs → stage i f) :
    ∃ e, ∀ f, f ∈ fs → Complete e f :=
  ⟨code i,fun f hf => covers i f (old f hf)⟩

#print axioms old_checker
#print axioms pind_reflect
#print axioms machine_bridge
#print axioms output_sound
#print axioms finite_old_group
end L1926
