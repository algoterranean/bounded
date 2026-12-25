import GrammarNamedSentence

/-! Exact universal-theory specialization and decoded input-size bounds.
This does not silently identify a sorted VPV or binary PV1 syntax with
the tagged language: any proposed interpretation has an explicit
standard-truth and universal-axiom obligation. -/
namespace ATG.GrammarNamedBridge
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped FirstOrder
open ATG.GrammarNamedModel ATG.GrammarNamedSentence
open ATG.GrammarRecords ATG.GrammarCYKCost

theorem decoded_size {G : List Bool} {q : Nat} {eps : Bool} {rs : List Rule}
    (hd : decodeGrammar G=some (q,eps,rs)) :
    q≤ G.length ∧ rs.length≤ G.length ∧ width q≤ G.length+1 := by
  obtain ⟨hq,body,hG,hr,hno⟩ :=
    (ATG.GrammarListCheck.decodeGrammar_certificate _ _ _ _).mp hd
  have hl := ATG.GrammarListCheck.rowsLocal_length _ _ _ hr
  have hlen := congrArg List.length hG
  simp [List.length_append,hl] at hlen
  have hwidth : 1≤ ruleWidth q := by unfold ruleWidth; omega
  have hmul := Nat.mul_le_mul_left rs.length hwidth
  have hw := Nat.log2_le_self q
  unfold width
  omega

theorem stageBudget_mono (q q' n r r' f : Nat) (hq : q≤ q') (hr : r≤ r') :
    stageBudget q n r f≤ stageBudget q' n r' f := by
  unfold stageBudget
  gcongr

theorem actual_decoded_stage_bound {G F : List Bool} {q n : Nat} {eps : Bool}
    {rs : List Rule} (hd : decodeGrammar G=some (q,eps,rs)) :
    (stageRun q n rs F n).2≤
      n*stageBudget G.length n G.length F.length+1 := by
  have hs := decoded_size hd
  exact (stageRun_cost q n rs F n).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left n (stageBudget_mono q _ n _ _ _ hs.1 hs.2.1)) 1)

/-- Every standard-true universal theory using the expanded operations
is a subset of UT. Its actual models inherit the same two truth profiles. -/
theorem universal_subset (T : Lang.Theory) (hU : T.IsUniversal) (hstd : Val ⊨ T) :
    T⊆UT := by
  intro φ hφ
  exact ⟨hU.isUniversal_of_mem hφ,hstd.realize_of_mem φ hφ⟩

theorem universal_named_independence (T : Lang.Theory) (hU : T.IsUniversal)
    (hstd : Val ⊨ T) :
    ¬(T ⊨ᵇ N_term) ∧ ¬(T ⊨ᵇ N_term.not) := by
  have hsub:=universal_subset T hU hstd
  letI : Val ⊨ T := hstd
  letI : Cut ⊨ T := Theory.Model.mono cut_models_UT hsub
  constructor
  · intro h
    exact cut_Nterm_false ((Theory.models_sentence_iff.mp h) (Theory.ModelType.of T Cut))
  · intro h
    exact ((Theory.models_sentence_iff.mp h) (Theory.ModelType.of T Val)) std_Nterm

/-- Sound-calculus corollary, stated with the soundness requirement
explicit; this does not substitute a generic calculus for an unverified
VPV or PV1 translation. -/
theorem universal_named_nonproof (T : Lang.Theory) (hU : T.IsUniversal)
    (hstd : Val ⊨ T) (Proves : Lang.Theory→Lang.Sentence→Prop)
    (sound : ∀ A φ,Proves A φ → A ⊨ᵇ φ) :
    ¬Proves T N_term ∧ ¬Proves T N_term.not := by
  have h:=universal_named_independence T hU hstd
  exact ⟨fun hp=>h.1 (sound _ _ hp),fun hp=>h.2 (sound _ _ hp)⟩

#print axioms decoded_size
#print axioms stageBudget_mono
#print axioms actual_decoded_stage_bound
#print axioms universal_subset
#print axioms universal_named_independence
#print axioms universal_named_nonproof
end ATG.GrammarNamedBridge
