import PaperIPumpingLaminar1076

namespace ATG.PaperIPumpingAncestorStrict1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingParent1075 ATG.PaperIPumpingAncestry1075 ATG.PaperIPumpingAncestorSpan1075
open ATG.PaperIPumpingLaminar1076

def strictFormula : Formula :=
  (imp (le (free 0) (free 1))
    (all (free 2) fun v=>imp (lt v (free 2)) (imp (atRow (free 2) (free 0) v 0)
      (all (free 3) fun i=>all (free 3) fun k=>imp (spanF (free 3) v i k 1)
        (or (eq v (free 6)) (or (lt i (free 4)) (lt (free 5) k))))))) 0

def strictEnv (M : Model) (h N C i k start : M.Num) : NEnv M :=
  push h (push N (push C (push i (push k (fun _=>start)))))

theorem strict_sem (M : Model) (t h N C lo hi start : M.Num) (A P : M.Str) :
    Eval M (push t (strictEnv M h N C lo hi start)) (containsStr M A P) strictFormula  ↔ 
      (M.le t h  →  ∀ v,strict M v N  →  row M N t v A  → 
        ∀ i k,Span M C P v i k  →  v=start∨strict M i lo∨strict M hi k) := by
  simp only [strictFormula,strictEnv,containsStr,Span,Field,spanF,fieldF,atRow,addr,row,
    imp,all,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,eq,free,idxM,pbit,
    pairE,pairT_model,numeral,evalNatTerm_generic,nv,Eval,evalTerm,push,strict,
    if_true,if_false,Nat.one_ne_zero,add]
  constructor
  · intro H ht v hv hr i k hs
    exact H ht v hv.1 hv hr i hs.1.1 k hs.2.1 hs
  · intro H ht v _ hv hr i _ k _ hs
    exact H ht v hv hr i k hs

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (HC : Check M q n N P W T B)
include HC

theorem ancestor_strict (start h lo hi : M.Num) (D A : M.Str)
    (hStart : strict M start N)
    (hSpan : Span M (capM M q n N) P start lo hi)
    (hG : ∀ j v,strict M j N  →  strict M v N  → 
      (row M N j v D ↔ Parent M (capM M q n N) P j v))
    (HR : RunI M N start h D D A (fun _=>False)) :
    ∀ t,M.le t h  →  ∀ v,strict M v N  →  row M N t v A  → 
      ∀ i k,Span M (capM M q n N) P v i k  →  v=start∨strict M i lo∨strict M hi k := by
  let ns:=strictEnv M h N (capM M q n N) lo hi start
  let ss:=containsStr M A P
  have he (t : M.Num) : Eval M (push t ns) ss strictFormula  ↔ 
      (M.le t h  →  ∀ v,strict M v N  →  row M N t v A  → 
        ∀ i k,Span M (capM M q n N) P v i k  →  v=start∨strict M i lo∨strict M hi k) :=
    strict_sem M t h N _ lo hi start A P
  intro t
  apply (he t).mp
  apply induction_at F HV strictFormula ns ss
  · apply (he M.zero).mpr
    intro h0 v hv hV i k hs
    obtain ⟨c,hc,hC,huni⟩ := HR.2.2.1 M.zero h0
    exact Or.inl ((huni v hv hV).trans (huni start hStart HR.2.1).symm)
  · intro t IH
    apply (he (suc M t)).mpr
    intro ht v hv hV i k hs
    have ht' := strict_le_trans F HV S _ _ _ ((F.B11 _ _).mp (le_refl F _)) ht
    obtain ⟨u,hu,hU,_⟩ := HR.2.2.1 t ht'.1
    have hPar := (hG u v hu hv).mp ((HR.2.2.2 t ht' u hu v hv hU hV).2 (fun a=>a))
    obtain ⟨i',k',hs',_,_⟩ := span_exists F HV S HC hu
    by_cases hu0:u=M.zero
    · have hv0 := parent_unique F HV S HC u v M.zero hu hPar (Or.inl ⟨hu0,rfl⟩)
      have hEq : u=v := hu0.trans hv0.symm
      have hsU : Span M (capM M q n N) P u i k := hEq.symm ▸ hs
      have hIH := (he t).mp IH ht'.1 u hu hU i k hsU
      exact hEq ▸ hIH
    · have hh := parent_contains F HV S HC u v i' k' i k hu hu0 hPar hs' hs
      have hC := ancestor_span_contains F HV S HC start h lo hi D A hStart hSpan hG HR t ht'.1 u hu hU i' k' hs'
      exact Or.inr (hh.2.2.imp (fun h=>strict_le_trans F HV S _ _ _ h hC.1)
        (fun h=>le_strict_trans F HV S _ _ _ hC.2 h))

/-- With two actual parent runs, a containing node is visited by the
contained node's path. Equality of intervals forces node equality. -/
theorem contains_visits (u v i k i' k' h : M.Num) (DA DB A B : M.Str)
    (hu : strict M u N) (hv : strict M v N)
    (huh : M.le u h) (hvh : M.le v h)
    (hU : Span M (capM M q n N) P u i k) (hV : Span M (capM M q n N) P v i' k')
    (hC : M.le i' i ∧ M.le k k')
    (hGA : ∀ j x,strict M j N  →  strict M x N  → 
      (row M N j x DA ↔ Parent M (capM M q n N) P j x))
    (hGB : ∀ j x,strict M j N  →  strict M x N  → 
      (row M N j x DB ↔ Parent M (capM M q n N) P j x))
    (hA : RunI M N u h DA DA A (fun _=>False))
    (hB : RunI M N v h DB DB B (fun _=>False)) :
    Visits M N h A v := by
  have hUV := (span_valid F HV S HC hu hU).1
  have ho : Overlap M i k i' k' :=
    ⟨strict_le_trans F HV S _ _ _ hUV hC.2,le_strict_trans F HV S _ _ _ hC.1 hUV⟩
  rcases overlap_visits F HV S HC u v i k i' k' h DA DB A B hu hv huh hvh hU hV ho hGA hGB hA hB with h|⟨t,ht,hT⟩
  · exact h
  · rcases ancestor_strict F HV S HC v h i' k' DB B hv hV hGB hB t ht u hu hT i k hU with he|hh|hh
    · exact ⟨M.zero,F.B9 _,he ▸ hA.2.1⟩
    · exact False.elim (hh.2 (F.B7 _ _ hh.1 hC.1))
    · exact False.elim (hh.2 (F.B7 _ _ hh.1 hC.2))

theorem span_eq_node (R : RUN M) (u v lo hi : M.Num)
    (hu : strict M u N) (hv : strict M v N)
    (hU : Span M (capM M q n N) P u lo hi) (hV : Span M (capM M q n N) P v lo hi) :
    u=v := by
  obtain ⟨DA,A,hGA,hA⟩ := parent_run F HV S HC R u N hu
  obtain ⟨DB,B,hGB,hB⟩ := parent_run F HV S HC R v N hv
  obtain ⟨t,ht,hT⟩ := contains_visits F HV S HC u v lo hi lo hi N DA DB A B hu hv hu.1 hv.1
    hU hV ⟨le_refl F _,le_refl F _⟩ hGA hGB hA hB
  rcases ancestor_strict F HV S HC u N lo hi DA A hu hU hGA hA t ht v hv hT lo hi hV with he|h|h
  · exact he.symm
  · exact False.elim (h.2 rfl)
  · exact False.elim (h.2 rfl)

#print axioms strict_sem
#print axioms ancestor_strict
#print axioms contains_visits
#print axioms span_eq_node
end ATG.PaperIPumpingAncestorStrict1076
