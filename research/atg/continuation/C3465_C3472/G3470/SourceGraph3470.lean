import ValWidth3470

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace G3470
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixBudget PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
open scoped Classical

def tableBit3470 (d:Nat)(p:Formula) : Formula :=
  acquireBitRel d p nativeν (free 5) (free 6) (free 7) (free 8) (free 0) 0

def tableSrc3470 (M:Model)(s:SEnv M)(n:NEnv M)(d:Nat)(p:Formula)(Z:M.Str):Prop :=
  M.length Z=suc M (M.mul (M.mul (rowsI M (n 5) d) (nv M 8)) (suc M (n 7))) ∧
  ∀ j,strict M j (M.length Z)→(M.bit j Z↔Eval M (push j n) s (tableBit3470 d p))

theorem table_source_exact (M:Model)(H:Satisfies M V0.Axiom)(s:SEnv M)(n:NEnv M)
    (d:Nat)(p:Formula)(hp:NoSE p=true)(Z:M.Str) :
    tableSrc3470 M s n d p Z ↔ PopulatedTableI M (n 4) (n 5) (n 7) (n 6) d
      (expandM M (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) (n 4) s p) Z := by
  unfold tableSrc3470 PopulatedTableI
  apply and_congr Iff.rfl
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  have hh:=tableBit_semI M H d 0 p hp nativeν
    (free 5) (free 6) (free 7) (free 8) (free 0) (push j n) s
    (fun i=>nativeν_stable i 0) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _)
  have he : (fun i=>V M (push j n) s 0 (nativeν i)) =
      (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) := by
    funext i
    unfold nativeν
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  rw [he] at hh
  change Eval M (push j n) s (tableBit3470 d p)↔_ at hh
  exact iff_congr Iff.rfl hh

def emitSrc3470 (M:Model)(D rows L:M.Num)(Z V:M.Str):Prop :=
  M.length V=suc M (MMarkerAddr M rows L) ∧
  ∀ j,strict M j (M.length V)→
    (M.bit j V↔Eval M (fun i=>if i=0 then j else if i=1 then rows else if i=2 then L else D) (fun _=>Z) emitFormula)

theorem emit_source_exact (M:Model)(D rows L:M.Num)(Z V:M.Str):
    emitSrc3470 M D rows L Z V ↔
    M.length V=suc M (MMarkerAddr M rows L) ∧
    ∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M D rows L j Z) := by
  unfold emitSrc3470
  apply and_congr Iff.rfl
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  exact iff_congr Iff.rfl (emit_native_semI M _ _)

-- All candidate source graphs with the exact bounded coordinates give
-- the same represented formula, not just the accompanying good witness.
theorem table_src_unique (M:Model)(H:Satisfies M V0.Axiom)(s:SEnv M)(n:NEnv M)(d:Nat)(p:Formula)
    (Z Z':M.Str)(h:tableSrc3470 M s n d p Z)(h':tableSrc3470 M s n d p Z') : Z=Z' := by
  have he:=h.1.trans h'.1.symm
  apply strExt M H Z Z' he
  intro j hj
  exact (h.2 j hj).trans (h'.2 j (he ▸ hj)).symm

theorem emit_src_unique (M:Model)(H:Satisfies M V0.Axiom)(D rows L:M.Num)
    (Z V V':M.Str)(h:emitSrc3470 M D rows L Z V)(h':emitSrc3470 M D rows L Z V') : V=V' := by
  have he:=h.1.trans h'.1.symm
  apply strExt M H V V' he
  intro j hj
  exact (h.2 j hj).trans (h'.2 j (he ▸ hj)).symm

#print axioms table_source_exact
#print axioms emit_source_exact
#print axioms table_src_unique
#print axioms emit_src_unique
end G3470
