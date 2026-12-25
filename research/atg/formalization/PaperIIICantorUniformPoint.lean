import PaperIIICantorOracleLower
import GuardedPowerAxiomEnumeration
import GuardedExactScope

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open scoped Computability
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def rationalPoint (r:BoxCode) : ResourcePoint := (boxX r,boxY r)

def ratPowerEmit (p : Nat) (r : Nat×Nat) (j : Nat) : Option Nat :=
  let ad:=j.unpair.2.unpair
  if 0<ad.1 ∧ ad.1<ad.2 ∧ ad.1*r.2<r.1*ad.2 then
    some (variableClosedCode (ad,p^(j.unpair.1+1))) else none

theorem ratPowerEmit_prim (p:Nat) : Primrec₂ (ratPowerEmit p) := by
  let U := (Nat×Nat)×Nat
  have hr:Primrec (@Prod.fst (Nat×Nat) Nat):=Primrec.fst
  have hj:Primrec (@Prod.snd (Nat×Nat) Nat):=Primrec.snd
  have hk:=Primrec.fst.comp (Primrec.unpair.comp hj)
  have had:=Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hj))
  have ha:=Primrec.fst.comp had
  have hd:=Primrec.snd.comp had
  have hs:=Primrec.nat_lt.comp (Primrec.const 0) ha
  have hpr:=Primrec.nat_lt.comp ha hd
  have hl:=Primrec.nat_lt.comp (Primrec.nat_mul.comp ha (Primrec.snd.comp hr))
    (Primrec.nat_mul.comp (Primrec.fst.comp hr) hd)
  have hm:=natPow_prim.comp (Primrec.const p) (Primrec.succ.comp hk)
  exact Primrec.ite (hs.and (hpr.and hl))
    (Primrec.option_some.comp (variableClosedCode_prim.comp (had.pair hm))) (Primrec.const none)

theorem ratPowerEmit_exact (p:Nat) (r:Nat×Nat) (hr:0<r.2) (z:FullFormula) :
    (∃ j, ratPowerEmit p r j=some (godelFull z)) ↔
      ∃ a d k,0<a ∧ a<d ∧ rate a d<rate r.1 r.2 ∧
        z=universalClose (guardedNativeGrant a d (p^(k+1))) := by
  constructor
  · rintro ⟨j,hj⟩
    unfold ratPowerEmit at hj
    dsimp only at hj
    split at hj
    · rename_i h
      rw [variableClosedCode_exact] at hj
      have hRate : rate j.unpair.2.unpair.1 j.unpair.2.unpair.2<rate r.1 r.2 := by
        apply (ATGPaperIIICantorCompactKernel.fracLT_iff _ _ (h.1.trans h.2.1) hr).mp
        exact h.2.2
      exact ⟨_,_,j.unpair.1,h.1,h.2.1,hRate,(godelFull_injective (Option.some.inj hj)).symm⟩
    · simp at hj
  · rintro ⟨a,d,k,ha,had,hRate,rfl⟩
    have h := (ATGPaperIIICantorCompactKernel.fracLT_iff (a,d) r (ha.trans had) hr).mpr hRate
    change a*r.2<r.1*d at h
    refine ⟨Nat.pair k (Nat.pair a d),?_⟩
    simp [ratPowerEmit,Nat.unpair_pair,ha,had,h,variableClosedCode_exact]

def ratMixedEmit (c:Nat.Partrec.Code) (p q:Nat) (r:BoxCode) (j:Nat) : Option Nat :=
  if j.unpair.1=0 then baseAxiomEmit c j.unpair.2
  else if j.unpair.1=1 then ratPowerEmit p r.1 j.unpair.2
  else ratPowerEmit q r.2 j.unpair.2

theorem ratMixedEmit_prim (c:Nat.Partrec.Code) (p q:Nat) : Primrec₂ (ratMixedEmit c p q) := by
  have hr:Primrec (@Prod.fst BoxCode Nat):=Primrec.fst
  have hj:Primrec (@Prod.snd BoxCode Nat):=Primrec.snd
  have htag:=Primrec.fst.comp (Primrec.unpair.comp hj)
  have hi:=Primrec.snd.comp (Primrec.unpair.comp hj)
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) ((baseAxiomEmit_prim c).comp hi)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      ((ratPowerEmit_prim p).comp (Primrec.fst.comp hr) hi)
      ((ratPowerEmit_prim q).comp (Primrec.snd.comp hr) hi))

theorem ratMixedEmit_exact (c:Nat.Partrec.Code)
    (hc:∀ z,closedSeed V0.Axiom z↔∃ n,godelFull z∈c.eval n)
    (p q:Nat) (r:BoxCode) (hr:validBox r) (z:FullFormula) :
    closedTwoPrime p q (boxX r) (boxY r) 0 z ↔ ∃ j,ratMixedEmit c p q r j=some (godelFull z) := by
  have hd₁:0<r.1.2:=hr.1.trans_le hr.2.1
  have hd₂:0<r.2.2:=hr.2.2.1.trans_le hr.2.2.2
  rw [closedTwoPrime_zero_exact]
  constructor
  · rintro (h|h|h)
    · obtain ⟨j,hj⟩ := (baseAxiomEmit_exact c z).mpr ((hc z).mp h)
      exact ⟨Nat.pair 0 j,by simp [ratMixedEmit,Nat.unpair_pair,hj]⟩
    · obtain ⟨j,hj⟩ := (ratPowerEmit_exact p r.1 hd₁ z).mpr h
      exact ⟨Nat.pair 1 j,by simp [ratMixedEmit,Nat.unpair_pair,hj]⟩
    · obtain ⟨j,hj⟩ := (ratPowerEmit_exact q r.2 hd₂ z).mpr h
      exact ⟨Nat.pair 2 j,by simp [ratMixedEmit,Nat.unpair_pair,hj]⟩
  · rintro ⟨j,hj⟩
    unfold ratMixedEmit at hj
    split at hj
    · exact Or.inl ((hc z).mpr ((baseAxiomEmit_exact c z).mp ⟨_,hj⟩))
    · split at hj
      · exact Or.inr (Or.inl ((ratPowerEmit_exact p r.1 hd₁ z).mp ⟨_,hj⟩))
      · exact Or.inr (Or.inr ((ratPowerEmit_exact q r.2 hd₂ z).mp ⟨_,hj⟩))

def ratFiniteStage (c:Nat.Partrec.Code) (p q:Nat) (r:BoxCode) (k:Nat) : List Nat :=
  (List.range k).filterMap (ratMixedEmit c p q r)

theorem ratFiniteStage_prim (c:Nat.Partrec.Code) (p q:Nat) :
    Primrec₂ (ratFiniteStage c p q) := by
  exact Primrec.listFilterMap (Primrec.list_range.comp Primrec.snd)
    ((ratMixedEmit_prim c p q).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem ratFiniteStage_mono (c:Nat.Partrec.Code) (p q:Nat) (r:BoxCode) (k l:Nat) (h:k≤l)
    (z:FullFormula) : proofAxioms (ratFiniteStage c p q r k) z →
      proofAxioms (ratFiniteStage c p q r l) z := by
  simp only [proofAxioms,ratFiniteStage,List.mem_filterMap,List.mem_range]
  rintro ⟨j,hj,he⟩
  exact ⟨j,hj.trans_le h,he⟩

theorem ratFiniteStage_union (c:Nat.Partrec.Code)
    (hc:∀ z,closedSeed V0.Axiom z↔∃ n,godelFull z∈c.eval n)
    (p q:Nat) (r:BoxCode) (hr:validBox r) :
    closedTwoPrime p q (boxX r) (boxY r) 0 =
      fun z=>∃ k,proofAxioms (ratFiniteStage c p q r k) z := by
  funext z
  apply propext
  rw [ratMixedEmit_exact c hc p q r hr]
  simp only [proofAxioms,ratFiniteStage,List.mem_filterMap,List.mem_range]
  exact ⟨fun ⟨j,hj⟩=>⟨j+1,j,Nat.lt_succ_self _,hj⟩,fun ⟨k,j,_,hj⟩=>⟨j,hj⟩⟩

def ratProofEmit (c:Nat.Partrec.Code) (p q:Nat) (r:BoxCode) (goal j:Nat) : Option Nat :=
  let u:=Denumerable.ofNat (Nat×List (List Nat)) j
  if numericProofCheck (ratFiniteStage c p q r u.1,u.2,goal) && closedCodeCheck goal &&
      decide (godelFull (decodeFull goal)=goal) then some 0 else none

theorem ratProofEmit_prim (c:Nat.Partrec.Code) (p q:Nat) :
    Primrec₂ (fun x:BoxCode×Nat=>ratProofEmit c p q x.1 x.2) := by
  let U:=(BoxCode×Nat)×Nat
  have hx:Primrec (@Prod.fst (BoxCode×Nat) Nat):=Primrec.fst
  have hr:=Primrec.fst.comp hx
  have hg:=Primrec.snd.comp hx
  have hu:Primrec (fun x:U=>Denumerable.ofNat (Nat×List (List Nat)) x.2):=
    (Primrec.ofNat (Nat×List (List Nat))).comp Primrec.snd
  have ha:Primrec (fun x:U=>ratFiniteStage c p q x.1.1
      (Denumerable.ofNat (Nat×List (List Nat)) x.2).1):=
    (ratFiniteStage_prim c p q).comp hr (Primrec.fst.comp hu)
  have hc:=numericProofCheck_prim.comp (ha.pair ((Primrec.snd.comp hu).pair hg))
  have hsc:=closedCodeCheck_prim.comp hg
  have hcan:=Primrec.eq.comp (canonFullCode_prim.comp hg) hg
  have hp : PrimrecPred (fun x:U=>(
    numericProofCheck (ratFiniteStage c p q x.1.1
      (Denumerable.ofNat (Nat×List (List Nat)) x.2).1,(Denumerable.ofNat (Nat×List (List Nat)) x.2).2,x.1.2) &&
      closedCodeCheck x.1.2 && decide (godelFull (decodeFull x.1.2)=x.1.2))=true) := by
    apply ((Primrec.eq.comp hc (Primrec.const true)).and
      ((Primrec.eq.comp hsc (Primrec.const true)).and hcan)).of_eq
    intro x
    simp [Bool.and_eq_true,canonFullCode_exact,and_assoc]
  exact Primrec.ite hp (Primrec.const _) (Primrec.const _)

theorem ratProofEmit_exact (c:Nat.Partrec.Code)
    (hc:∀ z,closedSeed V0.Axiom z↔∃ n,godelFull z∈c.eval n)
    (p q:Nat) (r:BoxCode) (hr:validBox r) (z:FullFormula) :
    (∃ j,ratProofEmit c p q r (godelFull z) j=some 0) ↔ mixedPointTheory p q (rationalPoint r) z := by
  change _ ↔ fullScoped 0 0 z ∧ Provable (closedTwoPrime p q (boxX r) (boxY r) 0) z
  rw [ratFiniteStage_union c hc p q r hr,directed_union_provable _ (ratFiniteStage_mono c p q r)]
  constructor
  · rintro ⟨j,hj⟩
    unfold ratProofEmit at hj
    dsimp only at hj
    split at hj
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨(closedCodeCheck_exact z).mp h.1.2,
        ⟨(Denumerable.ofNat (Nat×List (List Nat)) j).1,
        (codedProofCheck_exact _ z).mpr
          ⟨(Denumerable.ofNat (Nat×List (List Nat)) j).2,by
            rw [numericProofCheck_exact] at h
            exact h.1.1⟩⟩⟩
    · simp at hj
  · rintro ⟨hs,k,hk⟩
    obtain ⟨rs,hrs⟩:=(codedProofCheck_exact _ z).mp hk
    refine ⟨Encodable.encode (α:=Nat×List (List Nat)) (k,rs),?_⟩
    simp [ratProofEmit,numericProofCheck_exact,hrs,(closedCodeCheck_exact z).mpr hs,decodeFull_godel]

/-- Uniform actual partial-recursive theorem semidecision in the rational
point code and formula Gödel code, not a nonuniform selection of c.e. codes. -/
theorem rationalPoint_uniform_semidecision (p q:Nat) :
    ∃ f : (BoxCode×Nat)→.Nat,Partrec f ∧ ∀ r,validBox r→∀ z,
      (f (r,godelFull z)).Dom ↔ mixedPointTheory p q (rationalPoint r) z := by
  obtain ⟨c,hc⟩:=closedV0_godelEnumerable
  refine ⟨fun x=>Nat.rfindOpt (ratProofEmit c p q x.1 x.2),
    Partrec.rfindOpt (ratProofEmit_prim c p q).to_comp,?_⟩
  intro r hr z
  rw [Nat.rfindOpt_dom,←ratProofEmit_exact c hc p q r hr]
  constructor
  · rintro ⟨j,v,hj⟩
    refine ⟨j,?_⟩
    unfold ratProofEmit at hj ⊢
    dsimp only at hj ⊢
    rw [Option.mem_def] at hj
    split at hj
    · rename_i hh
      simp only [if_pos hh]
    · simp at hj
  · rintro ⟨j,hj⟩
    exact ⟨j,0,hj⟩

#print axioms ratPowerEmit_prim
#print axioms ratPowerEmit_exact
#print axioms ratMixedEmit_prim
#print axioms ratMixedEmit_exact
#print axioms ratFiniteStage_prim
#print axioms ratFiniteStage_mono
#print axioms ratFiniteStage_union
#print axioms ratProofEmit_prim
#print axioms ratProofEmit_exact
#print axioms rationalPoint_uniform_semidecision
end
end ATG.GuardedResourcePrograms
