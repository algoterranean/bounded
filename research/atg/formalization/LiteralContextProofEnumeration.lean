import LiteralAllProofEnumeration

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- Same actual numeric fold as the closed proof checker, except that the
    target is the independently supplied literal judgment. -/
def contextNumericCheck (A : List Nat) (rs : List (List Nat)) (J : CodeJudgment) : Bool :=
  let v:=numericFold A rs
  v.1 && v.2.contains J

theorem contextNumericCheck_prim :
    Primrec (fun x : List Nat×List (List Nat)×CodeJudgment=>contextNumericCheck x.1 x.2.1 x.2.2) := by
  let U:=List Nat×List (List Nat)×CodeJudgment
  have hA : Primrec (fun x:U=>x.1) := Primrec.fst
  have hR : Primrec (fun x:U=>x.2.1) := Primrec.fst.comp Primrec.snd
  have hJ : Primrec (fun x:U=>x.2.2) := Primrec.snd.comp Primrec.snd
  have hF:=numericFold_prim.comp hA hR
  exact boolAnd_prim.comp (Primrec.fst.comp hF) (containsJ_prim.comp (Primrec.snd.comp hF) hJ)

theorem contextNumericCheck_exact (A : List Nat) (Γ : List FullFormula) (p : FullFormula) :
    Derives (proofAxioms A) Γ p ↔ ∃ rs,contextNumericCheck A rs (judgmentCode (Γ,p))=true := by
  rw [proofRows_iff]
  constructor
  · rintro ⟨us,hu,hj⟩
    refine ⟨us.map encodeRule,?_⟩
    have hm : (us.map encodeRule).map decodeRule=us := by
      simp [List.map_map,Function.comp_def,decodeRule_code]
    simp only [contextNumericCheck,numericFold_exact,hm,Bool.and_eq_true,rowsCheck_exact]
    exact ⟨hu,by simpa [List.map_map] using
      (codedList_mem judgmentCode_inj (Γ,p) (us.map ProofRule.conclusion)).mpr hj⟩
  · rintro ⟨rs,hr⟩
    refine ⟨rs.map decodeRule,?_⟩
    simp only [contextNumericCheck,numericFold_exact,Bool.and_eq_true,rowsCheck_exact] at hr
    refine ⟨hr.1,?_⟩
    apply (codedList_mem judgmentCode_inj (Γ,p) ((rs.map decodeRule).map ProofRule.conclusion)).mp
    simpa [List.map_map] using hr.2

theorem directed_union_derives (T : Nat→Theory)
    (hm : ∀ i j,i≤j→∀ p,T i p→T j p) (Γ : List FullFormula) (p : FullFormula) :
    Derives (fun p=>∃ i,T i p) Γ p ↔ ∃ i,Derives (T i) Γ p := by
  constructor
  · intro d
    obtain ⟨L,hL,hd⟩:=derives_finite_support d
    obtain ⟨i,hi⟩:=finite_stage_support T hm L hL
    exact ⟨i,derives_mono hi hd⟩
  · rintro ⟨i,hd⟩
    exact derives_mono (fun _ h=>⟨i,h⟩) hd

theorem stagedContextCheck_exact (c : Nat.Partrec.Code) (T : Theory)
    (hc : ∀ z,T z↔∃ n,godelFull z∈c.eval n) (Γ : List FullFormula) (p : FullFormula) :
    Derives T Γ p ↔ ∃ k rs,
      contextNumericCheck (finiteAxiomStage c k) rs (judgmentCode (Γ,p))=true := by
  rw [finiteAxiomStage_union c T hc,directed_union_derives _ (finiteAxiomStage_mono c)]
  exact exists_congr (fun k=>contextNumericCheck_exact _ Γ p)

def contextSearch (c : Nat.Partrec.Code) (J : CodeJudgment) (n : Nat) : Option Nat :=
  let x:=Denumerable.ofNat (Nat×List (List Nat)) n
  if contextNumericCheck (finiteAxiomStage c x.1) x.2 J then some 0 else none

theorem contextSearch_prim (c : Nat.Partrec.Code) : Primrec₂ (contextSearch c) := by
  let U:=CodeJudgment×Nat
  have hx : Primrec (fun z:U=>Denumerable.ofNat (Nat×List (List Nat)) z.2) :=
    (Primrec.ofNat _).comp Primrec.snd
  have hA := (finiteAxiomStage_prim c).comp (Primrec.fst.comp hx)
  have hR := Primrec.snd.comp hx
  have h := contextNumericCheck_prim.comp (hA.pair (hR.pair Primrec.fst))
  exact Primrec.ite (Primrec.eq.comp h (Primrec.const true)) (Primrec.const _) (Primrec.const _)

theorem contextSearch_dom (c : Nat.Partrec.Code) (T : Theory)
    (hc : ∀ z,T z↔∃ n,godelFull z∈c.eval n) (Γ : List FullFormula) (p : FullFormula) :
    (Nat.rfindOpt (contextSearch c (judgmentCode (Γ,p)))).Dom ↔ Derives T Γ p := by
  rw [stagedContextCheck_exact c T hc Γ p,Nat.rfindOpt_dom]
  constructor
  · rintro ⟨i,w,hw⟩
    let x:=Denumerable.ofNat (Nat×List (List Nat)) i
    unfold contextSearch at hw
    dsimp only at hw
    split at hw
    · rename_i h
      exact ⟨x.1,x.2,h⟩
    · simp at hw
  · rintro ⟨k,rs,h⟩
    refine ⟨Encodable.encode (α:=Nat×List (List Nat)) (k,rs),0,?_⟩
    simp [contextSearch,h]

/-- Uniform c.e. derivability of every literal context and goal pair, not
    just a fixed closed conclusion. The single semidecision consumes the
    actual pair of numeric syntax codes. -/
theorem literal_uniform_derivation_semidecision (T : Theory) (hT:GodelEnumerable T) :
    ∃ f : CodeJudgment→.Nat,Partrec f ∧
      ∀ Γ p,(f (judgmentCode (Γ,p))).Dom↔Derives T Γ p := by
  obtain ⟨c,hc⟩:=hT
  exact ⟨fun J=>Nat.rfindOpt (contextSearch c J),Partrec.rfindOpt (contextSearch_prim c).to_comp,
    contextSearch_dom c T hc⟩

theorem literal_uniform_semantic_semidecision (T : Theory) (hT:GodelEnumerable T) :
    ∃ f : CodeJudgment→.Nat,Partrec f ∧
      ∀ Γ p,(f (judgmentCode (Γ,p))).Dom↔
        ∀ M : Model.{0,0},Satisfies M T→∀ n s,ContextHolds M n s Γ→Holds M n s p := by
  obtain ⟨f,hf,h⟩:=literal_uniform_derivation_semidecision T hT
  exact ⟨f,hf,fun Γ p=>(h Γ p).trans (literal_context_complete T Γ p)⟩

end
end ATG.GuardedResourcePrograms
#print axioms ATG.GuardedResourcePrograms.contextNumericCheck_prim
#print axioms ATG.GuardedResourcePrograms.contextNumericCheck_exact
#print axioms ATG.GuardedResourcePrograms.contextSearch_prim
#print axioms ATG.GuardedResourcePrograms.contextSearch_dom
#print axioms ATG.GuardedResourcePrograms.literal_uniform_derivation_semidecision
#print axioms ATG.GuardedResourcePrograms.literal_uniform_semantic_semidecision
