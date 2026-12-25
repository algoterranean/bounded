import PaperIPumpingCopyOriginTable1075

namespace ATG.PaperIPumpingCopyOrigin1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBarePow
open ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
set_option maxHeartbeats 1500000
noncomputable section
variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

def encodes (M:Model)(tag j r:M.Num):Slot M→Prop
  | .outside v=>tag=M.zero∧j=M.zero∧r=v
  | .context i v=>tag=M.one∧j=i∧r=v
  | .inside v=>tag=nv M 2∧j=M.zero∧r=v

theorem origin_iff_slot {h:M.Num}(D:Masks M h)(k t tag j r:M.Num):
    Origin M D k t tag j r ↔∃ v,nodeLegal D k v∧target D k v t∧encodes M tag j r v := by
  constructor
  · rintro (⟨ht,hj,hl,hT⟩|⟨ht,hl,hT⟩|⟨ht,hj,hl,hT⟩)
    · exact ⟨.outside r,hl,hT,ht,hj,rfl⟩
    · exact ⟨.context j r,hl,hT,ht,rfl,rfl⟩
    · exact ⟨.inside r,hl,hT,ht,hj,rfl⟩
  · rintro ⟨v,hl,hT,he⟩
    cases v with
    | outside r'=>obtain ⟨rfl,rfl,rfl⟩:=he;exact Or.inl ⟨rfl,rfl,hl,hT⟩
    | context j' r'=>obtain ⟨rfl,rfl,rfl⟩:=he;exact Or.inr (Or.inl ⟨rfl,hl,hT⟩)
    | inside r'=>obtain ⟨rfl,rfl,rfl⟩:=he;exact Or.inr (Or.inr ⟨rfl,rfl,hl,hT⟩)

theorem origin_unique {h:M.Num}(D:Masks M h)(k t tag j r tag' j' r':M.Num)
    (h1:Origin M D k t tag j r)(h2:Origin M D k t tag' j' r'):
    tag=tag'∧j=j'∧r=r' := by
  obtain ⟨v,hv,hTv,hE⟩:=(origin_iff_slot A HV ss D k t tag j r).mp h1
  obtain ⟨w,hw,hTw,hE'⟩:=(origin_iff_slot A HV ss D k t tag' j' r').mp h2
  have e:=target_injective A HV ss D k t v w hv hw hTv hTw
  subst w
  cases v <;> obtain ⟨h1,h2,h3⟩:=hE <;> obtain ⟨h4,h5,h6⟩:=hE' <;>
    exact ⟨h1.trans h4.symm,h2.trans h5.symm,h3.trans h6.symm⟩

theorem origin_exists {h:M.Num}(D:Masks M h)(k t:M.Num)
    (ht:strict M t (copySize M D.out.total D.ctx.total D.inn.total k)):
    ∃ tag,M.le tag (nv M 2)∧∃ j,M.le j k∧∃ r,strict M r h∧Origin M D k t tag j r := by
  obtain ⟨v,hv,hT⟩:=target_inverse A HV ss D k t ht
  cases v with
  | outside r=>exact ⟨M.zero,A.B9 _,M.zero,A.B9 _,r,hv.1,Or.inl ⟨rfl,rfl,hv,hT⟩⟩
  | context j r=>exact ⟨M.one,by rw [←nv_one A HV ss];exact nv_le A 1 2 (by decide),
      j,hv.1.1,r,hv.2.1,Or.inr (Or.inl ⟨rfl,hv,hT⟩)⟩
  | inside r=>exact ⟨nv M 2,le_refl A _,M.zero,A.B9 _,r,hv.1,Or.inr (Or.inr ⟨rfl,rfl,hv,hT⟩)⟩

/-- Every dense new parse index has exactly one physical origin tuple
in one actual represented old-language table. -/
theorem actual_origin_unique_table {h:M.Num}(D:Masks M h)(k:M.Num) :
    ∃ P:M.Str,
      (∀ t tag j r,M.bit (originIdx M t tag j r) P ↔
      strict M t (copySize M D.out.total D.ctx.total D.inn.total k) ∧
      M.le tag (nv M 2) ∧ M.le j k ∧ strict M r h ∧ Origin M D k t tag j r) ∧
      ∀ t,strict M t (copySize M D.out.total D.ctx.total D.inn.total k) →
       ∃ tag j r,M.bit (originIdx M t tag j r) P ∧
       ∀ tag' j' r',M.bit (originIdx M t tag' j' r') P→tag=tag'∧j=j'∧r=r' := by
  obtain ⟨P,hP⟩:=actual_origin_table A HV ss D k
  refine ⟨P,hP,?_⟩
  intro t ht
  obtain ⟨tag,htag,j,hj,r,hr,hOrg⟩:=origin_exists A HV ss D k t ht
  refine ⟨tag,j,r,(hP _ _ _ _).mpr ⟨ht,htag,hj,hr,hOrg⟩,?_⟩
  intro tag' j' r' hb
  exact origin_unique A HV ss D k t tag j r tag' j' r' hOrg ((hP _ _ _ _).mp hb).2.2.2.2

#print axioms origin_iff_slot
#print axioms origin_unique
#print axioms origin_exists
#print axioms actual_origin_unique_table
end
end ATG.PaperIPumpingCopyOrigin1075
