import PaperIPumpingParent1075

/-! Genuine parent-chain histories and bounded numeric descent to root.
The path is supplied by the already checked EXP⇒RUN route. -/
namespace ATG.PaperIPumpingAncestry1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.RelDFA ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingParent1075
open ATGPaperIIICNBarePow
noncomputable section

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (HC : Check M q n N P W T B)
include HC

theorem parent_run (R : RUN M) (start h : M.Num) (hStart : strict M start N) :
    ∃ D A : M.Str,
      (∀ j v,strict M j N  →  strict M v N  → 
        (row M N j v D ↔ Parent M (capM M q n N) P j v)) ∧
      RunI M N start h D D A (fun _=>False) := by
  obtain ⟨D,hD,hG⟩ := parent_graph F HV S HC
  obtain ⟨E,hE,_⟩ := comprehension_of_satisfies M HV .falsum (fun _=>M.zero) S M.zero
  have hOne := parent_valid F HV S HC D hD hG
  have hValid : Valid M N start D D E :=
    ⟨hStart,hD,hD,le_trans F HV S _ _ _ hE (F.B9 _),fun j hj=>⟨hOne j hj,hOne j hj⟩⟩
  obtain ⟨A,hRun⟩ := R N start D D E hValid h E (le_trans F HV S _ _ _ hE (F.B9 _))
  have hNo (i : M.Num) : ¬M.bit i E := by
    intro hb
    have he := strict_le_trans F HV S _ _ _ (F.L1 i E hb) hE
    exact he.2 (F.B7 _ _ he.1 (F.B9 _))
  refine ⟨D,A,hG,hRun.1,hRun.2.1,hRun.2.2.1,?_⟩
  intro t ht u hu v hv hU hV
  exact ⟨False.elim,fun _=>(hRun.2.2.2 t ht u hu v hv hU hV).2 (hNo t)⟩

def descentFormula : Formula :=
  (imp (le (free 0) (free 2))
    (all (free 3) fun v=>imp (lt v (free 3)) (imp (atRow (free 3) (free 0) v 0)
      (or (eq v zero) (le (add v (free 0)) (free 1)))))) 0

omit F HV S HC in
theorem descent_sem (M : Model) (t start h N : M.Num) (A : M.Str) :
    Eval M (push t (push start (push h (fun _=>N)))) (fun _=>A) descentFormula  ↔ 
      (M.le t h → ∀ v,strict M v N → row M N t v A → v=M.zero∨M.le (M.add v t) start) := by
  simp only [descentFormula,imp,all,le,lt,atRow,addr,row,PaperI.NativeFormula.or,eq,zero,add,free,
    Eval,evalTerm,push,strict]
  constructor
  · intro H ht v hv hr; exact H ht v hv.1 hv hr
  · intro H ht v _ hv hr; exact H ht v hv hr

theorem descent_bound (start h : M.Num) (D A : M.Str)
    (hStart : strict M start N)
    (hG : ∀ j v,strict M j N  →  strict M v N  → 
      (row M N j v D ↔ Parent M (capM M q n N) P j v))
    (HR : RunI M N start h D D A (fun _=>False)) :
    ∀ t,M.le t h → ∀ v,strict M v N → row M N t v A → v=M.zero∨M.le (M.add v t) start := by
  let ns : NEnv M := push start (push h (fun _=>N))
  have he (t : M.Num) : Eval M (push t ns) (fun _=>A) descentFormula  ↔ 
      (M.le t h → ∀ v,strict M v N → row M N t v A → v=M.zero∨M.le (M.add v t) start) :=
    descent_sem M t start h N A
  intro t
  apply (he t).mp
  apply induction_at F HV descentFormula ns (fun _=>A)
  · apply (he M.zero).mpr
    intro ht v hv hV
    obtain ⟨c,hc,hC,huni⟩ := HR.2.2.1 M.zero ht
    have hvStart : v=start := (huni v hv hV).trans (huni start hStart HR.2.1).symm
    subst v
    exact Or.inr (by rw [F.B3]; exact le_refl F _)
  · intro t IH
    apply (he (suc M t)).mpr
    intro ht v hv hV
    -- From successor≤h, t<h by strict transitivity.
    have ht' : strict M t h := strict_le_trans F HV S _ _ _ ((F.B11 _ _).mp (le_refl F _)) ht
    obtain ⟨u,hu,hU,huUni⟩ := HR.2.2.1 t ht'.1
    have hPar := (hG u v hu hv).mp ((HR.2.2.2 t ht' u hu v hv hU hV).2 (fun a=>a))
    rcases (he t).mp IH ht'.1 u hu hU with hu0|hUle
    · have hE := parent_unique F HV S HC u v M.zero hu hPar (Or.inl ⟨hu0,rfl⟩)
      exact Or.inl hE
    · by_cases hv0 : v=M.zero
      · exact Or.inl hv0
      · have hu0 : u≠M.zero := by
          intro he
          exact hv0 (parent_unique F HV S HC u v M.zero hu hPar (Or.inl ⟨he,rfl⟩))
        have hVU := (parent_nonroot F HV S HC u v hu hu0 hPar).1
        have h1 := add_le_add_right F HV S (suc M v) u t (suc_le_of_strict F _ _ hVU)
        have hEq : M.add (suc M v) t=M.add v (suc M t) := by rw [suc_add F HV S,F.B4]
        rw [hEq] at h1
        exact Or.inr (le_trans F HV S _ _ _ h1 hUle)

theorem descent_root (start h : M.Num) (D A : M.Str)
    (hStart : strict M start N) (hH : M.le start h)
    (hG : ∀ j v,strict M j N  →  strict M v N  → 
      (row M N j v D ↔ Parent M (capM M q n N) P j v))
    (HR : RunI M N start h D D A (fun _=>False)) :
    row M N h M.zero A := by
  obtain ⟨v,hv,hV,_⟩ := HR.2.2.1 h (le_refl F _)
  rcases descent_bound F HV S HC start h D A hStart hG HR h (le_refl F _) v hv hV with he|he
  · exact he ▸ hV
  · have hEq : M.add v h=h :=
      F.B7 _ _ (le_trans F HV S _ _ _ he hH) (by rw [add_comm F HV S]; exact F.B8 _ _)
    have h0 := add_cancel_right F HV S v M.zero h (by rw [hEq,zero_add F HV S])
    exact h0 ▸ hV

#print axioms parent_run
#print axioms descent_sem
#print axioms descent_bound
#print axioms descent_root
end
end ATG.PaperIPumpingAncestry1075
