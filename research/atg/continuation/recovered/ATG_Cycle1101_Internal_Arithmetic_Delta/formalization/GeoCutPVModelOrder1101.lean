import GeoCutPVModelBool1101

/-! Total discrete order and basic cancellation in arbitrary PV arithmetic
models with restricted ordinary induction. We use only open induction plus
one bounded existential and one bounded universal open-matrix instance
(predecessors and antisymmetry), both available in ordinary T₂¹. -/
namespace ATG.GeoCutPVModelOrder1101
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101
noncomputable section
set_option maxHeartbeats 3000000

def OneBlockINDModel (M:Structure):Prop:=
  (∀ {n:Nat}(b:Term (n+1))(p:OpenFormula (n+2))(x:Env M n),
    Holds M x (ordinaryIND (.someLE b (.openF p))))∧
  (∀ {n:Nat}(b:Term (n+1))(p:OpenFormula (n+2))(x:Env M n),
    Holds M x (ordinaryIND (.allLE b (.openF p))))

theorem single_induction (M:Structure){n:Nat}(p:BForm (n+1))(x:Env M n)
    (hI:Holds M x (ordinaryIND p))(P:M.Carrier→Prop)(hp:∀ y,Holds M (extend y x) (bEmbed p)↔P y)
    (hb:P (zeroM M))(hs:∀ y,P y→P (succM M y)):∀ y,P y:=by
  intro y;apply (hp y).mp
  apply hI
  · change Holds M x (instanceOf (bEmbed p) z)
    rw [holds_instance,value_zM];exact (hp _).mpr hb
  · intro w hw
    change Holds M (extend w x) (ordinaryParent p)
    unfold ordinaryParent;rw [holds_subst,successor_env];exact (hp _).mpr (hs w ((hp w).mp hw))

theorem le_totalM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(b:M.Carrier):
    ∀ a,M.le a b∨M.le b a:=by
  let p:OpenFormula 2:=.or (.le (.var 0) (.var 1)) (.le (.var 1) (.var 0))
  apply open_induction M hi p ![b] (fun a=>M.le a b∨M.le b a)
  · intro a;rfl
  · exact Or.inl (zero_leM M h _)
  · intro a ha
    rcases ha with ha|ha
    · by_cases he:a=b
      · subst a;exact Or.inr (right_mono M h hi _ _ (le_reflM M h hi _))
      · exact Or.inl ((succ_leM M h _ _).mpr ⟨ha,he⟩)
    · exact Or.inr (right_mono M h hi _ _ ha)

theorem le_zero_eq (M:Structure)(h:AxModel M)(hi:OpenINDModel M):∀ a,M.le a (zeroM M)→a=zeroM M:=by
  let p:OpenFormula 1:=.imp (.le (.var 0) z) (.eq (.var 0) z)
  apply open_induction M hi p Fin.elim0 (fun a=>M.le a (zeroM M)→a=zeroM M)
  · intro a;change (M.le a (value M z (extend a Fin.elim0))→a=value M z (extend a Fin.elim0))↔_;rw [value_zM]
  · intro _;rfl
  · intro a ih ha
    have he:=(succ_leM M h _ _).mp ha
    exact (he.2 (ih he.1)).elim

theorem succ_injectiveM (M:Structure)(h:AxModel M)(hi:OpenINDModel M):Function.Injective (succM M):=by
  intro a b hab;by_contra hn
  rcases le_totalM M h hi b a with hp|hp
  · have he:= (succ_leM M h _ _).mpr ⟨hp,hn⟩
    rw [hab] at he;exact not_succ_le_self M h b he
  · have he:= (succ_leM M h _ _).mpr ⟨hp,Ne.symm hn⟩
    rw [←hab] at he;exact not_succ_le_self M h a he

theorem succ_le_cancelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(b:M.Carrier):
    ∀ a,M.le (succM M a) (succM M b)→M.le a b:=by
  let p:OpenFormula 2:=.imp (.le (succ (.var 0)) (succ (.var 1))) (.le (.var 0) (.var 1))
  apply open_induction M hi p ![b] (fun a=>M.le (succM M a) (succM M b)→M.le a b)
  · intro a;rfl
  · intro _;exact zero_leM M h _
  · intro a ih ha
    have he:=(succ_leM M h _ _).mp ha
    apply (succ_leM M h _ _).mpr
    refine ⟨ih he.1,?_⟩
    intro hab;exact he.2 (congrArg (succM M) hab)

theorem succ_le_iffM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):
    M.le (succM M a) (succM M b)↔M.le a b:=⟨succ_le_cancelM M h hi b a, succ_le_succM M h hi⟩

theorem predecessorM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):
    ∀ a,a=zeroM M∨∃ b,M.le b a∧succM M b=a:=by
  let p:OpenFormula 2:=.or (.eq (.var 1) z) (.eq (succ (.var 0)) (.var 1))
  let f:BForm 1:=.someLE (.var 0) (.openF p)
  have hP:∀ a:M.Carrier,Holds M (extend a Fin.elim0) (bEmbed f)↔a=zeroM M∨∃ b,M.le b a∧succM M b=a:=by
    intro a
    unfold f;rw [some_sem]
    change (∃ b:M.Carrier,M.le b a∧(a=value M z (extend b (extend a Fin.elim0))∨succM M b=a))↔_
    simp only [value_zM]
    constructor
    · rintro ⟨b,hb,h0|h1⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b,hb,h1⟩
    · rintro (h0|⟨b,hb,h1⟩)
      · exact ⟨zeroM M,zero_leM M h _,Or.inl h0⟩
      · exact ⟨b,hb,Or.inr h1⟩
  apply single_induction M f Fin.elim0 (hb.1 (.var 0) p Fin.elim0) _ hP
  · exact Or.inl rfl
  · intro a _;exact Or.inr ⟨a,right_mono M h hi _ _ (le_reflM M h hi _),rfl⟩

theorem le_antisymmM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):
    ∀ a b,M.le a b→M.le b a→a=b:=by
  let p:OpenFormula 2:=.imp (.le (.var 1) (.var 0)) (.eq (.var 1) (.var 0))
  let f:BForm 1:=.allLE (.var 0) (.openF p)
  have hP:∀ a:M.Carrier,Holds M (extend a Fin.elim0) (bEmbed f)↔∀ b,M.le a b→M.le b a→a=b:=by
    intro a
    unfold f;rw [all_sem]
    change (∀ b:M.Carrier,M.le b a→M.le a b→a=b)↔_
    exact ⟨fun h b hab hba=>h b hba hab,fun h b hba hab=>h b hab hba⟩
  apply single_induction M f Fin.elim0 (hb.2 (.var 0) p Fin.elim0) _ hP
  · intro b _ hba;exact (le_zero_eq M h hi b hba).symm
  · intro a ih b hab hba
    rcases predecessorM M h hi hb b with he|⟨c,hc,he⟩
    · subst b;exact ((succ_ne_zero M h a) (le_zero_eq M h hi _ hab)).elim
    · subst b
      exact congrArg (succM M) (ih c (succ_le_cancelM M h hi _ _ hab) (succ_le_cancelM M h hi _ _ hba))

theorem le_transM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    (b c:M.Carrier)(hbc:M.le b c):∀ a,M.le a b→M.le a c:=by
  let p:OpenFormula 3:=.imp (.le (.var 0) (.var 1)) (.le (.var 0) (.var 2))
  apply open_induction M hi p ![b,c] (fun a=>M.le a b→M.le a c)
  · intro a;rfl
  · intro _;exact zero_leM M h _
  · intro a ih ha
    have he:=(succ_leM M h _ _).mp ha
    apply (succ_leM M h _ _).mpr
    refine ⟨ih he.1,?_⟩
    intro hac
    subst c
    exact he.2 (le_antisymmM M h hi hb _ _ he.1 hbc)

#print axioms le_totalM
#print axioms succ_le_iffM
#print axioms le_antisymmM
#print axioms le_transM
end
end ATG.GeoCutPVModelOrder1101
