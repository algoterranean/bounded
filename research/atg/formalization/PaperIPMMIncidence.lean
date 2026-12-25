import PaperIPMMQueries

/-! Exact opposite fiber in the uniform layered-matching restriction
incidence relation: each full graph has precisely choose(N,l) compatible
restrictions, indexed by its l free complete paths. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {N k l : Nat}

def Choice (N l : Nat) := {S : Finset (Fin N) // S.card=l}
instance : Fintype (Choice N l) := by unfold Choice;infer_instance

def propagated (G : Graph N k) (S : Choice N l) (j : Layer k) : Finset (Fin N) :=
  S.val.map (frame G j.val).toEmbedding

theorem propagated_count (G : Graph N k) (S : Choice N l) (j : Layer k) : (propagated G S j).card=l := by
  simp [propagated,S.property]

theorem propagated_step (G : Graph N k) (S : Choice N l) (j : Fin k) :
    propagated G S j.succ=(propagated G S j.castSucc).map (G j).toEmbedding := by
  unfold propagated
  rw [show j.succ.val=j.val+1 from rfl,frame_step,Finset.map_map]
  rfl

theorem propagated_membership (G : Graph N k) (S : Choice N l) (j : Fin k) (v : Fin N) :
    G j v∈propagated G S j.succ↔v∈propagated G S j.castSucc := by
  rw [propagated_step]
  simp

def restrictGraph (G : Graph N k) (S : Choice N l) : Restriction N k l where
  live:=propagated G S
  count:=propagated_count G S
  fixed j:={
    toFun:=fun v=>⟨G j v.val,fun h=>v.property ((propagated_membership G S j v.val).mp h)⟩
    invFun:=fun v=>⟨(G j).symm v.val,fun h=>v.property (by simpa using (propagated_membership G S j ((G j).symm v.val)).mpr h)⟩
    left_inv:=fun v=>Subtype.ext (Equiv.symm_apply_apply _ _)
    right_inv:=fun v=>Subtype.ext (Equiv.apply_symm_apply _ _) }

theorem restrictGraph_compatible (G : Graph N k) (S : Choice N l) : Compatible G (restrictGraph G S) := by
  intro j v;rfl

def CompatibleRestrictions (G : Graph N k) (l : Nat) := {R : Restriction N k l // Compatible G R}

def fromRestriction (G : Graph N k) (R : CompatibleRestrictions G l) : Choice N l :=
  ⟨R.val.live 0,R.val.count 0⟩

theorem initial_free_exact (G : Graph N k) (S : Choice N l) :
    fromRestriction G ⟨restrictGraph G S,restrictGraph_compatible G S⟩=S := by
  apply Subtype.ext
  change propagated G S 0=S.val
  simp [propagated,frame]

theorem live_fixed_step (G : Graph N k) (R : CompatibleRestrictions G l) (j : Fin k) :
    R.val.live j.succ=(R.val.live j.castSucc).map (G j).toEmbedding := by
  ext v
  have he:=no_crossing R.val ⟨G,R.property⟩ j ((G j).symm v)
  simpa [Finset.mem_map] using he

theorem live_recover (G : Graph N k) (R : CompatibleRestrictions G l) :
    ∀ j : Layer k,propagated G (fromRestriction G R) j=R.val.live j := by
  intro j
  induction j using Fin.induction with
  | zero=>simp [propagated,frame,fromRestriction]
  | succ j ih=>rw [propagated_step,ih,live_fixed_step G R j]

theorem restriction_ext (R S : Restriction N k l) (G : Graph N k)
    (hR : Compatible G R) (hS : Compatible G S) (he : R.live=S.live) : R=S := by
  cases R with
  | mk RL RC RF=>
    cases S with
    | mk SL SC SF=>
      change RL=SL at he
      subst SL
      have h : RF=SF := by
        funext j;apply Equiv.ext;intro v;apply Subtype.ext
        exact (hR j v).symm.trans (hS j v)
      subst SF;rfl

def restrictionEquiv (G : Graph N k) (l : Nat) : Choice N l ≃ CompatibleRestrictions G l where
  toFun S:=⟨restrictGraph G S,restrictGraph_compatible G S⟩
  invFun:=fromRestriction G
  left_inv:=initial_free_exact G
  right_inv R:=by
    apply Subtype.ext
    exact restriction_ext _ _ G (restrictGraph_compatible G _) R.property (funext (live_recover G R))

instance (G : Graph N k) : Fintype (CompatibleRestrictions G l) := Fintype.ofEquiv _ (restrictionEquiv G l)

theorem choice_count : Fintype.card (Choice N l)=N.choose l := by
  let p := (Finset.univ : Finset (Fin N)).powersetCard l
  let e : Choice N l ≃ p :=
    { toFun:=fun S=>⟨S.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,S.property⟩⟩
      invFun:=fun S=>⟨S.val,(Finset.mem_powersetCard.mp S.property).2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem compatible_restriction_count (G : Graph N k) : Fintype.card (CompatibleRestrictions G l)=N.choose l := by
  rw [←Fintype.card_congr (restrictionEquiv G l),choice_count]

#print axioms propagated_count
#print axioms propagated_step
#print axioms propagated_membership
#print axioms restrictGraph_compatible
#print axioms initial_free_exact
#print axioms live_fixed_step
#print axioms live_recover
#print axioms restriction_ext
#print axioms choice_count
#print axioms compatible_restriction_count
end
end PaperI.PMM
