import PaperIPumpingAncestorStrict1076

namespace ATG.PaperIPumpingAncestorIndex1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.RelDFA ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingParent1075 ATG.PaperIPumpingAncestry1075 ATG.PaperIPumpingAncestorStrict1076

def monotoneFormula : Formula :=
  (imp (and (le (free 2) (free 0)) (le (free 0) (free 1)))
    (all (free 3) fun v=>imp (lt v (free 3)) (imp (atRow (free 3) (free 0) v 0)
      (le v (free 4))))) 0
def monoEnv (M : Model) (h t0 N u : M.Num) : NEnv M :=
  push h (push t0 (push N (fun _=>u)))
theorem mono_sem (M : Model) (t h t0 N u : M.Num) (A : M.Str) :
    Eval M (push t (monoEnv M h t0 N u)) (fun _=>A) monotoneFormula  ↔ 
      (M.le t0 t∧M.le t h → ∀ v,strict M v N → row M N t v A → M.le v u) := by
  simp only [monotoneFormula,monoEnv,imp,PaperI.NativeFormula.and,all,lt,le,atRow,addr,row,mul,add,free,
    Eval,evalTerm,push,strict]
  constructor
  · intro H ht v hv hr; exact H ht v hv.1 hv hr
  · intro H ht v _ hv hr; exact H ht v hv hr

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (HC : Check M q n N P W T B)
include HC

theorem parent_le (j v : M.Num) (hj : strict M j N)
    (hP : Parent M (capM M q n N) P j v) : M.le v j := by
  by_cases hj0:j=M.zero
  · have he := parent_unique F HV S HC j v M.zero hj hP (Or.inl ⟨hj0,rfl⟩)
    exact he.symm ▸ (hj0.symm ▸ le_refl F M.zero)
  · exact (parent_nonroot F HV S HC j v hj hj0 hP).1.1

theorem parent_run_monotone (start h t0 u : M.Num) (D A : M.Str)
    (hu : strict M u N) (ht0 : M.le t0 h) (hU : row M N t0 u A)
    (hG : ∀ j v,strict M j N  →  strict M v N  → 
      (row M N j v D ↔ Parent M (capM M q n N) P j v))
    (HR : RunI M N start h D D A (fun _=>False)) :
    ∀ t,M.le t0 t → M.le t h → ∀ v,strict M v N → row M N t v A → M.le v u := by
  let ns:=monoEnv M h t0 N u
  let ss : SEnv M:=fun _=>A
  have he (t : M.Num) : Eval M (push t ns) ss monotoneFormula  ↔ 
      (M.le t0 t∧M.le t h → ∀ v,strict M v N → row M N t v A → M.le v u) :=
    mono_sem M t h t0 N u A
  have hSame (t : M.Num) (ht : t=t0) (v : M.Num) (hv : strict M v N)
      (hV : row M N t v A) : M.le v u := by
    subst t
    obtain ⟨c,hc,hC,huniq⟩ := HR.2.2.1 t0 ht0
    have he := (huniq v hv hV).trans (huniq u hu hU).symm
    exact he.symm ▸ le_refl F _
  intro t htl hth v hv hV
  have H := induction_at F HV monotoneFormula ns ss
    ((he M.zero).mpr (fun ht v hv hV=>hSame M.zero (F.B7 _ _ (F.B9 _) ht.1) v hv hV))
    (by
      intro t IH
      apply (he (suc M t)).mpr
      intro ht v hv hV
      by_cases hEq : suc M t=t0
      · exact hSame _ hEq v hv hV
      have ht0' : M.le t0 t := (F.B11 _ _).mpr ⟨ht.1,Ne.symm hEq⟩
      have hth' : strict M t h := strict_le_trans F HV S _ _ _ ((F.B11 _ _).mp (le_refl F _)) ht.2
      obtain ⟨w,hw,hW,_⟩ := HR.2.2.1 t hth'.1
      have hPar := (hG w v hw hv).mp ((HR.2.2.2 t hth' w hw v hv hW hV).2 (fun x=>x))
      exact le_trans F HV S _ _ _ (parent_le F HV S HC w v hw hPar)
        ((he t).mp IH ⟨ht0',hth'.1⟩ w hw hW)) t
  exact (he t).mp H ⟨htl,hth⟩ v hv hV

theorem parent_run_index (start h v : M.Num) (D A : M.Str)
    (hStart : strict M start N) (hv : strict M v N)
    (hG : ∀ j x,strict M j N  →  strict M x N  → 
      (row M N j x D ↔ Parent M (capM M q n N) P j x))
    (HR : RunI M N start h D D A (fun _=>False))
    (hV : ∃ t,M.le t h∧row M N t v A) : M.le v start := by
  obtain ⟨t,ht,hr⟩ := hV
  exact parent_run_monotone F HV S HC start h M.zero start D A hStart (F.B9 _) HR.2.1 hG HR t (F.B9 _) ht v hv hr

#print axioms mono_sem
#print axioms parent_le
#print axioms parent_run_monotone
#print axioms parent_run_index
end ATG.PaperIPumpingAncestorIndex1076
