import PaperIOrdinaryVerifier

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace G3470
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixBudget PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
open scoped Classical

def guarded (p:Formula) : Formula :=
  .and (.eq (.length 1) (.add (.var 0) .one)) (.and (.bit (.var 0) 1) p)

theorem guarded_noSE (p:Formula)(hp:NoSE p=true) : NoSE (guarded p)=true := by
  simp [guarded,NoSE,hp]

def params (M:Model)(r q w t:M.Num) : NEnv M :=
  fun i=>if i=0 then r else if i=1 then q else if i=2 then w else t

theorem guarded_marker (M:Model)(s:SEnv M)(r q w t:M.Num)(p:Formula) :
    MarkerForcingI M (params M r q w t) (suc M r) s (guarded p) := by
  intro a h
  change suc M r=M.add r M.one ∧ ((strict M r (suc M r)∧a r)∧_) at h
  exact ⟨r,rfl,h.2.1.2⟩

theorem guarded_eval (M:Model)(s:SEnv M)(r q w t:M.Num)(T:M.Str)
    (hL:M.length T=suc M r)(p:Formula) (hmark:M.bit r T) :
    Eval M (params M r q w t) (replaceTrace M s T) (guarded p) ↔
    Eval M (params M r q w t) (replaceTrace M s T) p := by
  change (M.length T=M.add r M.one ∧ (M.bit r T∧_)) ↔ _
  simp [hL,hmark,suc]

-- Generic actual compiler from archived bounded gate/generic renderer.
theorem generic_raw_cook (M:Model)(H:Satisfies M V0.Axiom)(s:SEnv M)
    (p:Formula)(hp:NoSE p=true)(S r q w t:M.Num)
    (hS:M.le (nv M 2) S)(hW:M.le (suc M r) S)(hr:M.le r S)
    (hq:M.le q S)(hw:M.le w S)(ht:M.le t S)(hs:∀j,M.le (M.length (s j)) S) :
    let ν := params M r q w t
    let p' := guarded p
    let W := suc M r
    let d := formulaDepth p'
    let B := mpow M S (fanDegree p')
    let U := commonU M W B d
    let L := commonLen M U
    let D := commonD M U
    let rows := rowsI M B d
    ∃ Z V:M.Str,
      PopulatedTableI M W B D L d (expandM M ν W s p') Z ∧
      M.length V = suc M (MMarkerAddr M rows L) ∧
      (∀ j,strict M j (M.length V)→ (M.bit j V↔MEmitBit M D rows L j Z)) ∧
      MarkedI M V ∧ M.length V≠M.one ∧
      (OrdinarySatI M V ↔ ∃ T:M.Str,M.length T=W∧
          Eval M ν (replaceTrace M s T) p) := by
  dsimp only
  let F:=basic_facts M H s
  let ν:=params M r q w t
  let p':=guarded p
  let W:=suc M r
  let d:=formulaDepth p'
  let B:=mpow M S (fanDegree p')
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  have hp':NoSE p'=true := guarded_noSE p hp
  obtain ⟨hwell,Z,V,hz,hV,hbits⟩:=prefix_raw_compilerI F H s p' hp' S W r q w t hS hW hr hq hw ht hs
  change MWell W B d (expandM M ν W s p') at hwell
  change PopulatedTableI M W B D L d (expandM M ν W s p') Z at hz
  change M.length V=suc M (MMarkerAddr M rows L) at hV
  change ∀j,strict M j (M.length V)→(M.bit j V↔MEmitBit M D rows L j Z) at hbits
  have hmi:strict M (MMarkerAddr M rows L) (M.length V) := by
    rw [hV]
    exact (F.B11 _ _).mp (le_refl F _)
  have hmv:M.bit (MMarkerAddr M rows L) V :=
    (hbits _ hmi).mpr (Or.inl rfl)
  have hne:M.length V≠M.one := by
    intro he
    have h0:suc M M.zero=M.one := zero_add F H s _
    rw [←h0, hV] at he
    exact marker_addr_nonzero M H s rows L (F.B2 _ _ he)
  have hbridge:=fixed_formula_raw_bridgeI F H s p' hp' ν W B Z V hwell
      (guarded_marker M s r q w t p) hz hV
      (by dsimp only; intro j hj; exact hbits j (hV.symm ▸ hj))
  refine ⟨Z,V,hz,hV,hbits,⟨_,hV,hmv⟩,hne,?_⟩
  rw [ordinary_sat_nonempty M V hne ν,hbridge]
  apply exists_congr
  intro T
  constructor
  · rintro ⟨hL,h⟩
    exact ⟨hL,h.2.2⟩
  · rintro ⟨hL,h⟩
    have hm:M.bit r T := by
      have hf:=basic_facts M H (fun _=>T)
      exact hf.L2 r T hL.symm
    exact ⟨hL,(guarded_eval M s r q w t T hL p hm).mpr h⟩

#print axioms guarded_noSE
#print axioms guarded_marker
#print axioms guarded_eval
#print axioms generic_raw_cook
end G3470
