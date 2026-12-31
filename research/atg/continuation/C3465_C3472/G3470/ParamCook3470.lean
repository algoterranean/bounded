import GenericCook3470

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace G3470
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixBudget PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
open scoped Classical

def eraseSE : Formula → Formula
  | .strEq i j => .and (.eq (.length i) (.length j))
      (.allLE (.length i) (.implies (V0.lt (.var 0) (.length i))
        (V0.iffB (.bit (.var 0) i) (.bit (.var 0) j))))
  | .not p => .not (eraseSE p)
  | .and p q => .and (eraseSE p) (eraseSE q)
  | .or p q => .or (eraseSE p) (eraseSE q)
  | .implies p q => .implies (eraseSE p) (eraseSE q)
  | .allLE t p => .allLE t (eraseSE p)
  | .someLE t p => .someLE t (eraseSE p)
  | p => p

theorem erase_noSE (p:Formula) : NoSE (eraseSE p)=true := by
  induction p <;> simp_all [eraseSE,NoSE,V0.lt,V0.iffB]

theorem strExt (M:Model)(H:Satisfies M V0.Axiom)(X Y:M.Str)
    (hl:M.length X=M.length Y)
    (hb:∀j,strict M j (M.length X)→(M.bit j X↔M.bit j Y)) :
    X=Y := by
  have h:=H (.bounded V0.SE) (V0.Axiom.basicOf (by simp [V0.basic]))
    (fun _=>M.zero) (pairEnv X Y)
  apply h
  refine ⟨hl,?_⟩
  intro j _ hj
  exact ⟨(hb j hj).mp,(hb j hj).mpr⟩

theorem erase_exact (M:Model)(H:Satisfies M V0.Axiom)(p:Formula) :
    ∀ (n:NEnv M)(s:SEnv M),Eval M n s (eraseSE p)↔Eval M n s p := by
  induction p with
  | strEq i j =>
    intro n s
    change (M.length (s i)=M.length (s j) ∧
      (∀x,M.le x (M.length (s i))→ strict M x (M.length (s i))→
       ((M.bit x (s i)→M.bit x (s j))∧(M.bit x (s j)→M.bit x (s i))))) ↔ s i=s j
    constructor
    · rintro ⟨hL,h⟩
      exact strExt M H _ _ hL (fun x hx=>⟨(h x hx.1 hx).1,(h x hx.1 hx).2⟩)
    · intro h
      rw [h]
      simp
  | allLE t p ih | someLE t p ih =>
    intro n s
    simp [eraseSE,Eval,ih]
  | not p ih => intros; simp [eraseSE,Eval,ih]
  | and p q h k | or p q h k | implies p q h k =>
    intros; simp [eraseSE,Eval,h,k]
  | falsum | truth | bit | eq | le => intros; rfl

def remap (k:Nat)(p:Formula) : Formula :=
  eraseSE (subBound (fun i=>.length (k+i)) id p)

-- Arbitrarily many exterior numeric parameters are reified by length words
-- at disjoint indices beyond the original finite string context.
theorem remap_exact (M:Model)(H:Satisfies M V0.Axiom)
    (p:Formula)(k m:Nat)(hk:2≤k)(hp:formulaScoped m k p)
    (n:NEnv M)(s s':SEnv M)
    (hN:∀i,i<m→M.length (s' (k+i))=n i)
    (hS:Agree k s' s)(T:M.Str)(ν:NEnv M) :
    Eval M ν (replaceTrace M s' T) (remap k p)↔
    Eval M n (replaceTrace M s T) p := by
  rw [remap,erase_exact M H,eval_subBound]
  apply formula_local p hp
  · intro i hi
    change M.length (replaceTrace M s' T (k+i))=n i
    have hn:k+i≠1 := by omega
    simp [replaceTrace,hn,hN i hi]
  · intro i hi
    change replaceTrace M s' T i=replaceTrace M s T i
    by_cases h:i=1 <;> simp [replaceTrace,h,hS i hi]

theorem all_param_raw_cook (M:Model)(H:Satisfies M V0.Axiom)
    (p:Formula)(k m:Nat)(hk:2≤k)(hp:formulaScoped m k p)
    (n:NEnv M)(s s':SEnv M)
    (hN:∀i,i<m→M.length (s' (k+i))=n i)
    (hS:Agree k s' s)(S r:M.Num)
    (h2:M.le (nv M 2) S)(hW:M.le (suc M r) S)(hr:M.le r S)
    (h0:M.le M.zero S)(hs:∀i,M.le (M.length (s' i)) S) :
    let p' := guarded (remap k p)
    let W:=suc M r
    let B:=mpow M S (fanDegree p')
    let d:=formulaDepth p'
    let U:=commonU M W B d
    let L:=commonLen M U
    let rows:=rowsI M B d
    ∃ V:M.Str,MarkedI M V∧M.length V=suc M (MMarkerAddr M rows L)∧
      (OrdinarySatI M V↔∃ T:M.Str,M.length T=W∧Eval M n (replaceTrace M s T) p) := by
  dsimp only
  obtain ⟨Z,V,hz,hV,hbits,hmark,hne,hbridge⟩:=
    generic_raw_cook M H s' (remap k p) (erase_noSE _) S r M.zero M.zero M.zero
      h2 hW hr h0 h0 h0 hs
  refine ⟨V,hmark,hV,hbridge.trans ?_⟩
  exact exists_congr (fun T=>and_congr_right (fun _=>remap_exact M H p k m hk hp n s s' hN hS T _))

#print axioms erase_noSE
#print axioms strExt
#print axioms erase_exact
#print axioms remap_exact
#print axioms all_param_raw_cook
end G3470
