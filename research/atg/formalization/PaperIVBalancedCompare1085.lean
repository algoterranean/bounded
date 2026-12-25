import PaperIVBalancedCircuitCompose1084

/-! Most-significant-difference comparison in every actual V0 model.
The local comparator scans little-endian cost bits from low to high;
each differing new bit overrides the prefix result. -/
namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open PaperIVBalanced1079 PaperIVBalanced1083 PaperIVBalanced1084
noncomputable section
set_option maxHeartbeats 3000000

def LexLess (M : Model) (a b : M.Str) (i : M.Num) : Prop :=
  ∃ j,strict M j i ∧ ¬M.bit j a ∧ M.bit j b ∧
    ∀ k,strict M k i→strict M j k→(M.bit k a↔M.bit k b)

def lexicalF (i : E) : P :=
  existsN i fun j=>PaperI.NativeFormula.and (lt j i)
    (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit j 0))
      (PaperI.NativeFormula.and (bit j 1)
        (all i fun k=>imp (PaperI.NativeFormula.and (lt k i) (lt j k))
          (iff (bit k 0) (bit k 1)))))

def stateAddr (M : Model) (D i : M.Num) : M.Num := M.add D (M.mul i (nv M 4))

def stateT (D i : E) : E := add D (mul i (numeral 4))

def compareInvariantF : Formula :=
  (iff (bit (stateT (free 1) (free 0)) 2) (lexicalF (free 0))) 0

def costStr {M : Model} (A B W : M.Str) : SEnv M :=
  fun j=>if j=0 then A else if j=1 then B else W

theorem compareInvariant_exact (M : Model) (D i : M.Num) (A B W : M.Str) :
    Eval M (push i (fun _=>D)) (costStr A B W) compareInvariantF ↔
      (M.bit (stateAddr M D i) W ↔ LexLess M A B i) := by
  simp [compareInvariantF,lexicalF,stateT,stateAddr,LexLess,strict,iff,imp,
    PaperI.NativeFormula.and,PaperI.NativeFormula.not,lt,bit,add,mul,one,succ,free,
    all,existsN,Eval,evalTerm,push,costStr,evalNatTerm_generic,suc,numeral,nv,
    ←and_assoc]
  grind

theorem lexLess_zero (M : Model) (F : BasicFacts M) (A B : M.Str) :
    ¬LexLess M A B M.zero := by
  rintro ⟨j,hj,_,_,_⟩
  exact hj.2 (F.B7 _ _ hj.1 (F.B9 _))

theorem lexLess_suc (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (A B : M.Str) (i : M.Num) :
    LexLess M A B (suc M i) ↔
      ((M.bit i A↔M.bit i B) ∧ LexLess M A B i) ∨ (¬M.bit i A ∧ M.bit i B) := by
  let F:=basic_facts M HV s
  constructor
  · rintro ⟨j,hj,ha,hb,hEq⟩
    have hj' := (F.B11 _ _).mpr hj
    by_cases he:j=i
    · subst j;exact Or.inr ⟨ha,hb⟩
    · have hs:strict M j i:=⟨hj',he⟩
      refine Or.inl ⟨hEq i ((F.B11 _ _).mp (le_refl F i)) hs, j,hs,ha,hb,?_⟩
      intro k hk hjk
      exact hEq k ((F.B11 _ _).mp hk.1) hjk
  · rintro (⟨he,j,hj,ha,hb,hEq⟩|⟨ha,hb⟩)
    · refine ⟨j,(F.B11 _ _).mp hj.1,ha,hb,?_⟩
      intro k hk hjk
      have hki: M.le k i:=(F.B11 _ _).mpr hk
      by_cases he':k=i
      · subst k;exact he
      · exact hEq k ⟨hki,he'⟩ hjk
    · refine ⟨i,(F.B11 _ _).mp (le_refl F i),ha,hb,?_⟩
      intro k hk hik
      have hki: M.le k i:=(F.B11 _ _).mpr hk
      exact False.elim (hik.2 (F.B7 _ _ hik.1 hki))

/-- Boolean normalization tail recurrence, as a purely propositional
statement, so it applies to actual bit predicates in arbitrary models. -/
theorem comparator_four_step (a b old d e f next : Prop)
    (hd:d↔Xor a b) (he:e↔Xor b old)
    (hf:f↔d∧e) (hn:next↔Xor old f) :
    next↔((a↔b)∧old)∨(¬a∧b) := by
  unfold Xor at *
  tauto

/-- Mux with two XORs and one AND, plus final equality. -/
theorem mux_three_step (select candidate current d u out : Prop)
    (hd:d↔Xor candidate current) (hu:u↔select∧d) (ho:out↔Xor current u) :
    out↔(select∧candidate)∨(¬select∧current) := by
  unfold Xor at *
  tauto

theorem mux_fixed_exact (select candidate current d u out : Prop)
    (hd:d↔Xor candidate current) (hu:u↔select∧d)
    (ho:out↔Xor current u) (hfix:out↔current) :
    select→(candidate↔current) := by
  have hm:=mux_three_step _ _ _ _ _ _ hd hu ho
  tauto

/-- Arbitrary-model comparator correctness by actual bounded induction,
not a meta-level induction over a nonstandard number of gates. -/
theorem comparator_prefix_correct (M : Model) (HV : Satisfies M V0.Axiom)
    (D w : M.Num) (A B W : M.Str)
    (hinit : ¬M.bit (stateAddr M D M.zero) W)
    (hstep : ∀ i,strict M i w →
      (M.bit (stateAddr M D (suc M i)) W↔
        ((M.bit i A↔M.bit i B)∧M.bit (stateAddr M D i) W)∨(¬M.bit i A∧M.bit i B))) :
    M.bit (stateAddr M D w) W↔LexLess M A B w := by
  let s:=costStr (M:=M) A B W
  let F:=basic_facts M HV s
  apply (compareInvariant_exact M D w A B W).mp
  apply bounded_induction F HV compareInvariantF (fun _=>D) s w
  · apply (compareInvariant_exact M D M.zero A B W).mpr
    exact ⟨fun h=>False.elim (hinit h),fun h=>False.elim (lexLess_zero M F A B h)⟩
  · intro i hi h
    apply (compareInvariant_exact M D (suc M i) A B W).mpr
    have hp:=(compareInvariant_exact M D i A B W).mp h
    rw [hstep i hi,lexLess_suc M HV s A B i,hp]

/-- Exactly the non-improvement condition when both ends of the emitted
comparator are pinned false. The statement remains meaningful on
nonstandard represented widths. -/
theorem comparator_pinned_nonimproving (M : Model) (HV : Satisfies M V0.Axiom)
    (D w : M.Num) (A B W : M.Str)
    (hinit : ¬M.bit (stateAddr M D M.zero) W)
    (hfinal : ¬M.bit (stateAddr M D w) W)
    (hstep : ∀ i,strict M i w →
      (M.bit (stateAddr M D (suc M i)) W↔
        ((M.bit i A↔M.bit i B)∧M.bit (stateAddr M D i) W)∨(¬M.bit i A∧M.bit i B))) :
    ¬LexLess M A B w := by
  exact fun h=>hfinal ((comparator_prefix_correct M HV D w A B W hinit hstep).mpr h)

end
end ATG.PaperIVBalanced1085
