import Std
namespace CaseNeutralIndependence

-- Broad interface: per-formula theorem sets and implication of proofs.
def Incl {F : Type} (W T : F → Prop) : Prop :=
  ∀ φ, W φ → T φ

def Independent {F : Type} (neg : F → F) (T : F → Prop) (d : F) : Prop :=
  ¬ T d ∧ ¬ T (neg d)

theorem weak_pcm_only {F : Type} (neg : F → F) (W T : F → Prop) (d : F)
    (PCM : Prop) (hweak : ¬ W d) (hinc : Incl W T)
    (hstrong : PCM → ¬ T (neg d)) : PCM → Independent neg W d := by
  intro hp
  exact ⟨hweak, fun hn => hstrong hp (hinc _ hn)⟩

theorem weaker_alternative_hypotheses {F : Type} (neg : F → F)
    (W T : F → Prop) (d : F) (PCM IOUS : Prop)
    (hweak : ¬ W d) (hinc : Incl W T) (hstrong : PCM → ¬ T (neg d))
    (ioImplies : IOUS → PCM) : (PCM ∨ IOUS) → Independent neg W d := by
  intro h
  rcases h with p | i
  · exact weak_pcm_only neg W T d PCM hweak hinc hstrong p
  · exact weak_pcm_only neg W T d PCM hweak hinc hstrong (ioImplies i)

-- Equality case supplies standard-soundness; inequality case uses
-- the existing stronger conditional nonproof. No truth assumption remains.
theorem case_neutral {F : Type} (neg : F → F) (W T : F → Prop) (d : F)
    (Equal B : Prop) (hweak : ¬ W d) (hinc : Incl W T)
    (hstandard : Equal → ¬ W (neg d))
    (hstrong : ¬ Equal → B → ¬ T (neg d)) :
    B → Independent neg W d := by
  classical
  intro b
  refine ⟨hweak, ?_⟩
  by_cases eq : Equal
  · exact hstandard eq
  · exact fun hn => hstrong eq b (hinc _ hn)

-- A common weak theory, arbitrary fixed family of formulations.
theorem family_case_neutral {I F : Type} (neg : F → F) (W : F → Prop)
    (T : I → F → Prop) (D : I → F) (Equal B : Prop)
    (hweak : ∀ i, ¬ W (D i)) (hinc : ∀ i, Incl W (T i))
    (hsound : ∀ i, Equal → ¬ W (neg (D i)))
    (hstrong : ∀ i, ¬ Equal → B → ¬ T i (neg (D i))) :
    B → ∀ i, Independent neg W (D i) :=
  fun b i => case_neutral neg W (T i) (D i) Equal B
      (hweak i) (hinc i) (hsound i) (hstrong i) b

theorem unconditional_if_inequality_branch_resolved {F : Type}
    (neg : F → F) (W : F → Prop) (d : F) (Equal : Prop)
    (hweak : ¬ W d) (hstandard : Equal → ¬ W (neg d))
    (remaining : ¬ Equal → ¬ W (neg d)) : Independent neg W d := by
  classical
  exact case_neutral neg W W d Equal True hweak (fun _ h => h)
    hstandard (fun h _ => remaining h) trivial

#print axioms weak_pcm_only
#print axioms weaker_alternative_hypotheses
#print axioms case_neutral
#print axioms family_case_neutral
#print axioms unconditional_if_inequality_branch_resolved
end CaseNeutralIndependence
