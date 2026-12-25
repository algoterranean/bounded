import PaperIPumpingMergeRows1076
import PaperIPumpingCopyLinkTable1076

/-! Exact abstract field semantics for local geometric proof agents.
They refer to the actual represented old-origin and link relations;
no hypothetical graph or guessed new physical bits are admitted. -/
namespace ATG.PaperIPumpingFieldMerge1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModEntail
open ATGPaperIIICNBarePow ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingCopyOrigin1075
open ATG.PaperIPumpingCopyLinks1076
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem mfield_copy {h:M.Num}(D:Masks M h)(k C0 t tag j r v:M.Num)(O P S L:M.Str)
    (f:Nat)(hf:f=0∨f=6)(hO:OriginTable M D k O)(horig:M.bit (originIdx M t tag j r) O):
    mfield M h k C0 O P S L t f v↔Field M C0 P r f v:=by
  unfold mfield Merged Field pbit
  rcases hf with rfl|rfl <;>
    simp only [true_or,or_true,nv_ne A 0 1 (by decide),nv_ne A 0 2 (by decide),
      nv_ne A 0 3 (by decide),nv_ne A 0 4 (by decide),nv_ne A 0 5 (by decide),
      nv_ne A 6 1 (by decide),nv_ne A 6 2 (by decide),nv_ne A 6 3 (by decide),
      nv_ne A 6 4 (by decide),nv_ne A 6 5 (by decide),false_or,false_and,and_false,or_false,and_true,true_and]
  all_goals exact copied_exact A HV ss D k C0 t _ v tag j r O P hO horig

theorem mfield_span (h k C0 t v:M.Num)(O P S L:M.Str)
    (f:Nat)(hf:f=1∨f=2):
    mfield M h k C0 O P S L t f v↔pbit M S t f v:=by
  unfold mfield Merged pbit
  rcases hf with rfl|rfl <;>
    simp only [true_or,or_true,nv_ne A 1 0 (by decide),nv_ne A 1 6 (by decide),
      nv_ne A 1 3 (by decide),nv_ne A 1 4 (by decide),nv_ne A 1 5 (by decide),
      nv_ne A 2 0 (by decide),nv_ne A 2 6 (by decide),nv_ne A 2 3 (by decide),
      nv_ne A 2 4 (by decide),nv_ne A 2 5 (by decide),false_or,false_and,and_false,or_false,and_true,true_and]

theorem mfield_link (h k C0 t v:M.Num)(O P S L:M.Str)
    (f:Nat)(hf:f=3∨f=4∨f=5):
    mfield M h k C0 O P S L t f v↔pbit M L t f v:=by
  unfold mfield Merged pbit
  rcases hf with rfl|rfl|rfl <;>
    simp only [true_or,or_true,nv_ne A 3 0 (by decide),nv_ne A 3 6 (by decide),nv_ne A 3 1 (by decide),nv_ne A 3 2 (by decide),
      nv_ne A 4 0 (by decide),nv_ne A 4 6 (by decide),nv_ne A 4 1 (by decide),nv_ne A 4 2 (by decide),
      nv_ne A 5 0 (by decide),nv_ne A 5 6 (by decide),nv_ne A 5 1 (by decide),nv_ne A 5 2 (by decide),
      false_or,false_and,and_false,or_false,and_true,true_and]

def ActualLinkTable (M:Model)(N h k a b C:M.Num)(P O L:M.Str):Prop:=
  ∀ t f v,M.bit (idxM M t f v) L↔
    strict M t N∧M.le f (nv M 5)∧M.le v C∧LinkSem M h k a b P O t f v

theorem actual_link (N h k a b C:M.Num)(P O:M.Str):
    ∃ L:M.Str,ActualLinkTable M N h k a b C P O L:=by
  obtain ⟨L,_,hL⟩:=link_table_create M HV ss N h k a b C P O
  exact ⟨L,hL⟩

theorem actual_link_field (N h k a b C t v:M.Num)(P O L:M.Str)(f:Nat)
    (hf:f=3∨f=4∨f=5)(ht:strict M t N)(hv:M.le v C)
    (hL:ActualLinkTable M N h k a b C P O L):
    pbit M L t f v↔LinkSem M h k a b P O t (nv M f) v:=by
  unfold pbit
  rw [hL]
  have hf':f≤5:=by rcases hf with rfl|rfl|rfl <;>decide
  exact ⟨fun h=>h.2.2.2,fun h=>⟨ht,nv_le A _ _ hf',hv,h⟩⟩

theorem merged_link_sem (N h k a b C C0 t v:M.Num)(P O S L:M.Str)(f:Nat)
    (hf:f=3∨f=4∨f=5)(ht:strict M t N)(hv:M.le v C)
    (hL:ActualLinkTable M N h k a b C P O L):
    mfield M h k C0 O P S L t f v↔LinkSem M h k a b P O t (nv M f) v:=
  (mfield_link A HV ss h k C0 t v O P S L f hf).trans (actual_link_field A HV ss N h k a b C t v P O L f hf ht hv hL)

theorem actual_link_shape (N h k a b C:M.Num)(P O L:M.Str)
    (hL:ActualLinkTable M N h k a b C P O L)
    (hSem:∀ t,strict M t N→∀ f:Nat,f=3∨f=4∨f=5→
      ∃ v,M.le v C∧LinkSem M h k a b P O t (nv M f) v∧
        ∀ v',M.le v' C→LinkSem M h k a b P O t (nv M f) v'→v'=v):
    LinkFields M N C L:=by
  have h (f:Nat)(hf:f=3∨f=4∨f=5):OneField M N C L f:=by
    intro t ht
    obtain ⟨v,hv,hvL,hu⟩:=hSem t ht f hf
    refine ⟨v,hv,?_⟩
    intro x hx
    rw [actual_link_field A HV ss N h k a b C t x P O L f hf ht hx hL]
    exact ⟨hu x hx,fun he=>he.symm ▸ hvL⟩
  exact ⟨h 3 (Or.inl rfl),h 4 (Or.inr (Or.inl rfl)),h 5 (Or.inr (Or.inr rfl))⟩

#print axioms mfield_copy
#print axioms mfield_span
#print axioms mfield_link
#print axioms actual_link
#print axioms actual_link_field
#print axioms merged_link_sem
#print axioms actual_link_shape
end
end ATG.PaperIPumpingFieldMerge1076
