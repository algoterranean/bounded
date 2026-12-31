import BlockPack3470

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace G3470
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixBudget PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
open scoped Classical

def graphParams (M:Model)(r q w t W B L D:M.Num):NEnv M :=
  fun i=> if i=0 then r else if i=1 then q else if i=2 then w else if i=3 then t
    else if i=4 then W else if i=5 then B else if i=6 then L else D

def rawCookGraph (M:Model)(s:SEnv M)(p:Formula)(S r q w t:M.Num)(Z V:M.Str):Prop :=
  let p':=guarded p
  let W:=suc M r
  let d:=formulaDepth p'
  let B:=mpow M S (fanDegree p')
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  tableSrc3470 M s (graphParams M r q w t W B L D) d p' Z ∧
  emitSrc3470 M D rows L Z V

theorem rawCook_graph_unique (M:Model)(H:Satisfies M V0.Axiom)(s:SEnv M)
    (p:Formula)(S r q w t:M.Num)(Z V Z' V':M.Str)
    (h:rawCookGraph M s p S r q w t Z V)(h':rawCookGraph M s p S r q w t Z' V') :
    Z=Z' ∧ V=V' := by
  have hz:=table_src_unique M H s _ _ _ Z Z' h.1 h'.1
  subst Z'
  exact ⟨rfl,emit_src_unique M H _ _ _ Z V V' h.2 h'.2⟩

theorem graph_params_exact (M:Model)(r q w t W B L D:M.Num):
    (fun i=>graphParams M r q w t W B L D (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3))=
    params M r q w t := by
  funext i
  by_cases h:i=0
  · simp [h,graphParams,params]
  by_cases h1:i=1
  · simp [h,h1,graphParams,params]
  by_cases h2:i=2 <;> simp [h,h1,h2,graphParams,params]

theorem exact_rawCook_graph (M:Model)(H:Satisfies M V0.Axiom)(s:SEnv M)
    (p:Formula)(hp:NoSE p=true)(S r q w t:M.Num)
    (hS:M.le (nv M 2) S)(hW:M.le (suc M r) S)(hr:M.le r S)
    (hq:M.le q S)(hw:M.le w S)(ht:M.le t S)(hs:∀j,M.le (M.length (s j)) S) :
    (∃ Z V:M.Str,rawCookGraph M s p S r q w t Z V) ∧
    (∀ Z V:M.Str,rawCookGraph M s p S r q w t Z V→
      MarkedI M V∧(OrdinarySatI M V↔∃ T:M.Str,M.length T=suc M r∧
        Eval M (params M r q w t) (replaceTrace M s T) p)) := by
  obtain ⟨Z,V,hz,hV,hbits,hmark,hne,hbridge⟩:=
    generic_raw_cook M H s p hp S r q w t hS hW hr hq hw ht hs
  let p':=guarded p
  let W:=suc M r
  let d:=formulaDepth p'
  let B:=mpow M S (fanDegree p')
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  let n:=graphParams M r q w t W B L D
  have he:tableSrc3470 M s n d p' Z := by
    apply (table_source_exact M H s n d p' (guarded_noSE p hp) Z).mpr
    have hn: (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) =
      params M r q w t :=graph_params_exact M r q w t W B L D
    rw [hn]
    exact hz
  have hG:rawCookGraph M s p S r q w t Z V :=
    ⟨he,(emit_source_exact M D rows L Z V).mpr ⟨hV,hbits⟩⟩
  refine ⟨⟨Z,V,hG⟩,?_⟩
  intro Z' V' h'
  obtain ⟨hEZ,hEV⟩:=rawCook_graph_unique M H s p S r q w t Z V Z' V' hG h'
  subst Z';subst V'
  exact ⟨hmark,hbridge⟩

#print axioms rawCook_graph_unique
#print axioms graph_params_exact
#print axioms exact_rawCook_graph
end G3470
