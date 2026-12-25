import PaperIIINativeEvalValid

namespace ATGPaperIIINativePackedLocal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativeSelector ATGPaperIIINativeSelectorEdge ATGPaperIIINativeSelectorDNF ATGPaperIIINativePhysicalLayout
open ATGPaperIIINativePlan ATGPaperIIINativeFieldExact ATGPaperIIINativeIteration ATGPaperIIINativeShapePreserve
open ATGPaperIIINativePackedProject ATGPaperIIINativeRailBound
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def headReadE (q b n T i h : E) : P :=
  let base := add (mul (add q (numeral 2)) b)
    (mul i (add (cOut q n T) (mul (numeral 2) (succ T))))
  bit (add base (add (add q (numeral 2)) h)) 0
def headBoundFormula : Formula :=
  let i:=free 0; let q:=free 1; let b:=free 2; let n:=free 3; let T:=free 4
  (all (succ n) fun h=>imp (headReadE q b n T i h) (le h i)) 0

theorem headBound_sem (M : Model) (q b n T i : M.Num) (W : M.Str) :
    Eval M (push i (env q b n T)) (fun _=>W) headBoundFormula ↔
      ∀ h,M.le h (suc M n)→RowRead M q b n T W i (inCol M q h)→M.le h i := by
  simp only [headBoundFormula,headReadE,all,imp,le,bit,free,add,mul,succ,one,numeral,Eval,evalTerm,push,env,
    evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv,cOut,cCell,cHead,RowRead,baseM,rankSizeM,rowSizeM,
    headBaseM,inCol,ATGPaperIIIV0Arith.suc,Nat.one_ne_zero,if_true,if_false,show (2:Nat)≠0 by decide,
    show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide]

theorem inputMove_bound_time (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (h h' a lim i : M.Num) (H : inputMoveM M h h' a lim) (hi : M.le h i) :
    M.le h' (suc M i) := by
  let BF:=basic_facts M HV s
  rcases H with ⟨_,⟨_,rfl⟩|H⟩|⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩
  · exact BF.B9 _
  · exact le_suc BF _ _ (le_trans BF HV s _ _ _ (H.symm ▸ le_suc BF _ _ (le_refl BF _)) hi)
  · exact le_suc BF _ _ hi
  · exact le_suc BF _ _ hi
  · exact suc_le_suc BF _ _ hi

/-- The real input head cannot reach beyond its elapsed step count. This
    bound follows from the exact supplied native plan and an actual old-language
    bounded induction, including freezes and clipped moves. -/
theorem packed_head_time_bound (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (n T : M.Num) (F W : M.Str)
    (Hinit : ∀ f,Well M (nv M C.q) n T f→(RowRead M (nv M C.q) (nv M (width C.q)) n T W M.zero (addr M (nv M C.q) n T f) ↔
      nativeInitTruth M (nv M C.q) n T (addr M (nv M C.q) n T f)))
    (Hstep : ∀ i,strict M i T→∃ S P,Selected M (nv M C.q) n T i F
        (RowRead M (nv M C.q) (nv M (width C.q)) n T W i) S ∧
      PlanFor M C n S P ∧ PlanBounds M C n i P ∧
      ∀ f,Well M (nv M C.q) n T f→(RowRead M (nv M C.q) (nv M (width C.q)) n T W (suc M i) (addr M (nv M C.q) n T f) ↔
        FieldTruth M (nv M C.q) n T S P (RowRead M (nv M C.q) (nv M (width C.q)) n T W i) f)) :
    ∀ i,M.le i T→∀ h,M.le h (suc M n)→
      RowRead M (nv M C.q) (nv M (width C.q)) n T W i (inCol M (nv M C.q) h)→M.le h i := by
  let s : SEnv M:=fun _=>W
  let BF:=basic_facts M HV s
  let q:=nv M C.q
  let b:=nv M (width C.q)
  intro i hi
  apply (headBound_sem M q b n T i W).mp
  apply bounded_induction BF HV headBoundFormula (env q b n T) s i
  · apply (headBound_sem M q b n T M.zero W).mpr
    have SH:=init_shape M HV s q n T (RowRead M q b n T W M.zero) Hinit
    have Hzero : RowRead M q b n T W M.zero (inCol M q M.zero) :=
      (Hinit (.input M.zero) (BF.B9 _)).mpr (Or.inr (Or.inl rfl))
    obtain ⟨p,hp,HH⟩:=SH.2.1
    have hp0: M.zero=p := (HH M.zero (BF.B9 _)).mp Hzero
    subst p
    intro h hh hbit
    have he: h=M.zero := (HH h hh).mp hbit
    subst h
    exact le_refl BF _
  · intro j hj ih
    apply (headBound_sem M q b n T (suc M j) W).mpr
    obtain ⟨S,P,hS,hP,hPb,hn⟩:=Hstep j (strict_le_trans BF HV s _ _ _ hj hi)
    have hOld: M.le S.h j := (headBound_sem M q b n T j W).mp ih S.h hS.2.2.1 hS.2.2.2.1
    have hNew:=inputMove_bound_time M HV s S.h P.h P.rule.inAct (suc M n) j hP.2.1 hOld
    intro h hh hbit
    have he:h=P.h:=(hn (.input h) hh).mp hbit
    exact he.symm ▸ hNew

#print axioms headBound_sem
#print axioms inputMove_bound_time
#print axioms packed_head_time_bound
end ATGPaperIIINativePackedLocal
