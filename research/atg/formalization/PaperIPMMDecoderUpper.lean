import PaperIPMMAdviceCount

/-! Per-full-graph decoder upper bound: after the deterministic script
recovers s labels, the remainder is an (l-s)-subset of the N-s other
labels. Encode it by a fixed cardinal bijection of the complement, not
by an unrestricted l-s list of N labels. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {N k l J r s : Nat}

def Remaining (D : Finset (Fin N)) := {v : Fin N // v∉D}
instance (D : Finset (Fin N)) : Fintype (Remaining D) := by unfold Remaining;infer_instance

theorem remaining_card (D : Finset (Fin N)) : Fintype.card (Remaining D)=N-D.card := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun v : Fin N=>v∈D))
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] at h
  change D.card+Fintype.card (Remaining D)=N at h
  omega

def remainingEquiv (D : Finset (Fin N)) (hD:D.card=s) : Remaining D ≃ Fin (N-s) :=
  Fintype.equivOfCardEq (by rw [remaining_card,hD,Fintype.card_fin])

def residual (S : Choice N l) (D : Finset (Fin N)) (hD:D.card=s) (hsub:D⊆S.val) : Choice (N-s) (l-s) :=
  ⟨(S.val.subtype (fun z=>z∉D)).map (remainingEquiv D hD).toEmbedding,by
    rw [Finset.card_map,Finset.card_subtype]
    have he : S.val.filter (fun z=>z∉D)=S.val\D := by ext z;simp
    rw [he,Finset.card_sdiff_of_subset hsub,S.property,hD]⟩

theorem residual_congr (S : Choice N l) (D E : Finset (Fin N)) (he:D=E)
    (hD:D.card=s) (hE:E.card=s) (hDS:D⊆S.val) (hES:E⊆S.val) :
    residual S D hD hDS=residual S E hE hES := by subst E;rfl

theorem residual_injective (S R : Choice N l) (D : Finset (Fin N)) (hD:D.card=s)
    (hS:D⊆S.val) (hR:D⊆R.val) (he:residual S D hD hS=residual R D hD hR) : S=R := by
  apply Subtype.ext
  ext z
  by_cases hz:z∈D
  · exact iff_of_true (hS hz) (hR hz)
  · have hh:=congrArg Subtype.val he
    change (S.val.subtype (fun z=>z∉D)).map (remainingEquiv D hD).toEmbedding=
      (R.val.subtype (fun z=>z∉D)).map (remainingEquiv D hD).toEmbedding at hh
    have he' := Finset.map_injective _ hh
    have h : (⟨z,hz⟩ : Remaining D)∈S.val.subtype (fun z=>z∉D)↔
        (⟨z,hz⟩ : Remaining D)∈R.val.subtype (fun z=>z∉D) := by rw [he']
    simpa using h

variable (G : Graph N k) (F : Family N k J)

def Witnessed (S : Choice N l) (s r : Nat) : Prop :=
  ∃ T : Finset (Edge N k),T.card≤r*s ∧ Nonempty (DecoderWitness G S T F s r)

def WitnessedChoices (l s r : Nat) := {S : Choice N l // Witnessed G F S s r}
instance : Fintype (WitnessedChoices G F l s r) := by unfold WitnessedChoices;infer_instance

structure Recovery (S : Choice N l) (s r : Nat) where
  script : BudgetScript J r k s
  recovered : Finset (Fin N)
  visibleEnd : Finset (Edge N k)
  card : recovered.card=s
  subset : recovered⊆S.val
  decodes : runDecoder G F (List.ofFn script.val) ∅ (edges G)=some (recovered,visibleEnd)

theorem recovery_exists (S : Choice N l) (h : Witnessed G F S s r) : Nonempty (Recovery G F S s r) := by
  obtain ⟨T,hT,⟨W⟩⟩:=h
  obtain ⟨ms,D,hlen,hsub,hcard,hrun,hmass⟩:=decode_all W hT
  obtain ⟨script,he⟩:=list_to_budget ms hlen hmass
  exact ⟨⟨script,D,visible G T D,hcard,hsub,he.symm ▸ hrun⟩⟩

def chosenRecovery (S : WitnessedChoices G F l s r) : Recovery G F S.val s r :=
  Classical.choice (recovery_exists G F S.val S.property)

def recoveryCode (S : WitnessedChoices G F l s r) : BudgetScript J r k s × Choice (N-s) (l-s) :=
  let R:=chosenRecovery G F S
  (R.script,residual S.val R.recovered R.card R.subset)

theorem recoveryCode_injective : Function.Injective (@recoveryCode N k l J r s G F) := by
  intro S U he
  let A:=chosenRecovery G F S
  let B:=chosenRecovery G F U
  have hs : A.script=B.script := congrArg Prod.fst he
  have h1:=A.decodes
  rw [hs,B.decodes] at h1
  have hd : B.recovered=A.recovered := congrArg Prod.fst (Option.some.inj h1)
  have hr : residual S.val A.recovered A.card A.subset=residual U.val B.recovered B.card B.subset := congrArg Prod.snd he
  have hb : B.recovered⊆U.val.val := B.subset
  rw [hd] at hb
  have hr' : residual S.val A.recovered A.card A.subset=residual U.val A.recovered A.card hb := by
    have he' : residual U.val B.recovered B.card B.subset=residual U.val A.recovered A.card hb := by
      exact residual_congr U.val _ _ hd _ _ _ _
    exact hr.trans he'
  exact Subtype.ext (residual_injective S.val U.val A.recovered A.card A.subset hb hr')

theorem witnessed_choice_count : Fintype.card (WitnessedChoices G F l s r)≤
    (J*r)^s*(s*k+1)^(r*s)*(N-s).choose (l-s) := by
  have h := Fintype.card_le_of_injective (@recoveryCode N k l J r s G F) (recoveryCode_injective G F)
  rw [Fintype.card_prod,choice_count] at h
  exact h.trans (Nat.mul_le_mul_right _ budgetScript_count)

#print axioms remaining_card
#print axioms residual_congr
#print axioms residual_injective
#print axioms recovery_exists
#print axioms recoveryCode_injective
#print axioms witnessed_choice_count
end
end PaperI.PMM
