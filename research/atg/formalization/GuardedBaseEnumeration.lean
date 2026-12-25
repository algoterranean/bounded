import GuardedBoundEnumeration
import GuardedApproxComputable

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

theorem rename_comp_bound (t : NTerm) :
    renameTerm Nat.succ id (renameTerm id Nat.succ t)=renameTerm Nat.succ Nat.succ t := by
  induction t <;> simp_all [renameTerm]

def dataTermConst (t : NTerm) : SyntaxData := (godelTerm t,termScopeBound t)
def dataBoundConst (p : Formula) : SyntaxData := (godelBound p,boundedScopeBound p)

def dataIff (a b : SyntaxData) : SyntaxData :=
  dataJoin 7 (dataJoin 9 a b) (dataJoin 9 b a)

def dataLt (a b : SyntaxData) : SyntaxData :=
  dataJoin 7 (dataJoin 4 a b) (dataUnary 6 (dataJoin 2 a b))

theorem dataIff_prim : Primrec₂ dataIff :=
  (dataJoin_prim 7).comp ((dataJoin_prim 9).comp Primrec.fst Primrec.snd)
    ((dataJoin_prim 9).comp Primrec.snd Primrec.fst)
theorem dataLt_prim : Primrec₂ dataLt :=
  (dataJoin_prim 7).comp ((dataJoin_prim 4).comp Primrec.fst Primrec.snd)
    ((dataUnary_prim 6).comp ((dataJoin_prim 2).comp Primrec.fst Primrec.snd))

/-- Construct the actual literal V0.COMP instance from two natural
    constructor-tree indices. The two term views are capture-avoiding
    shifts under the fresh string and bit-index binders. -/
def compAxiomData (a b : Nat) : SyntaxData :=
  let u := termData (0,1) a
  let v := termData (1,1) a
  let q := boundData 1 b
  let c := dataJoin 4 (dataTermConst (.length 0)) u
  let d := dataLt (dataTermConst (.var 0)) v
  let e := dataIff (dataBoundConst (.bit (.var 0) 0)) q
  dataUnary 10 (dataUnary 0 (dataJoin 7 c (dataJoin 10 u (dataJoin 9 d e))))

theorem compAxiomData_prim : Primrec₂ compAxiomData := by
  have h1 : Primrec (@Prod.fst Nat Nat) := Primrec.fst
  have h2 : Primrec (@Prod.snd Nat Nat) := Primrec.snd
  have hu := termData_prim.comp (Primrec.const (0,1)) h1
  have hv := termData_prim.comp (Primrec.const (1,1)) h1
  have hq := boundData_prim.comp (Primrec.const 1) h2
  have hc := (dataJoin_prim 4).comp (Primrec.const (dataTermConst (.length 0))) hu
  have hd := dataLt_prim.comp (Primrec.const (dataTermConst (.var 0))) hv
  have he := dataIff_prim.comp (Primrec.const (dataBoundConst (.bit (.var 0) 0))) hq
  exact (dataUnary_prim 10).comp ((dataUnary_prim 0).comp
    ((dataJoin_prim 7).comp hc ((dataJoin_prim 10).comp hu ((dataJoin_prim 9).comp hd he))))

theorem compAxiomData_exact (a b : Nat) :
    compAxiomData a b =
      (godelFull (V0.comp (decodeTerm a) (decodeBound b)),
       fullScopeBound (V0.comp (decodeTerm a) (decodeBound b))) := by
  simp [compAxiomData,termData,boundData,shiftedBound_exact, V0.comp,V0.lt,V0.iffB,
    dataJoin,dataUnary,dataLt,dataIff,dataTermConst,dataBoundConst,
    godelTerm,godelBound,godelFull,termScopeBound,boundedScopeBound,fullScopeBound,
    rename_comp_bound, Nat.succ_eq_add_one]
  constructor <;> rfl

def closeData (z : SyntaxData) : Nat :=
  closeCode 7 (closeCode 9 z.1 z.2) z.2

theorem closeData_prim : Primrec closeData :=
  (closeCode_prim 7).comp ((closeCode_prim 9).comp Primrec.fst Primrec.snd) Primrec.snd

theorem closeData_exact (p : FullFormula) :
    closeData (godelFull p,fullScopeBound p)=godelFull (universalClose p) := by
  simp only [closeData,closeCodeN,closeCodeS,universalClose]

def basicCodeList : List Nat := V0.basic.map (fun p=>godelFull (universalClose (.bounded p)))
def basicCodeDefault : Nat := godelFull (universalClose (.bounded V0.B1))

def v0AxiomCode (n : Nat) : Nat :=
  if n.unpair.1=0 then basicCodeList.getD n.unpair.2 basicCodeDefault
  else closeData (compAxiomData n.unpair.2.unpair.1 n.unpair.2.unpair.2)

theorem v0AxiomCode_prim : Primrec v0AxiomCode := by
  have ht := Primrec.fst.comp Primrec.unpair
  have hp := Primrec.snd.comp Primrec.unpair
  have hb := (Primrec.list_getD basicCodeDefault).comp (Primrec.const basicCodeList) hp
  have hi := Primrec.unpair.comp hp
  have hc := closeData_prim.comp (compAxiomData_prim.comp (Primrec.fst.comp hi) (Primrec.snd.comp hi))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) hb hc

theorem basicCode_exact (j : Nat) :
    ∃ p, p∈V0.basic ∧ basicCodeList.getD j basicCodeDefault=godelFull (universalClose (.bounded p)) := by
  let p:=V0.basic.getD j V0.B1
  refine ⟨p,?_,?_⟩
  · by_cases h : j<V0.basic.length
    · change V0.basic.getD j V0.B1 ∈ V0.basic
      rw [List.getD_eq_getElem V0.basic V0.B1 h]
      exact List.getElem_mem h
    · rw [show p=V0.B1 by exact List.getD_eq_default V0.basic V0.B1 (Nat.le_of_not_gt h)]
      simp [V0.basic]
  · exact List.getD_map V0.basic V0.B1 (fun p=>godelFull (universalClose (.bounded p)))

theorem v0AxiomCode_sound (n : Nat) :
    ∃ z,closedSeed V0.Axiom z ∧ v0AxiomCode n=godelFull z := by
  unfold v0AxiomCode
  split
  · obtain ⟨p,hp,hcode⟩ := basicCode_exact n.unpair.2
    exact ⟨universalClose (.bounded p),⟨.bounded p,V0.Axiom.basicOf hp,rfl⟩,hcode⟩
  · let p := V0.comp (decodeTerm n.unpair.2.unpair.1) (decodeBound n.unpair.2.unpair.2)
    refine ⟨universalClose p,⟨p,V0.Axiom.compOf _ _,rfl⟩,?_⟩
    rw [compAxiomData_exact,closeData_exact]

theorem v0AxiomCode_complete (z : FullFormula) (hz : closedSeed V0.Axiom z) :
    ∃ n,v0AxiomCode n=godelFull z := by
  obtain ⟨w,hw,rfl⟩ := hz
  cases hw with
  | basicOf hp =>
    obtain ⟨j,hj,hjp⟩ := List.mem_iff_getElem.mp hp
    refine ⟨Nat.pair 0 j,?_⟩
    simp only [v0AxiomCode,Nat.unpair_pair,if_pos (show (0:Nat)=0 from rfl)]
    change (V0.basic.map (fun p=>godelFull (universalClose (.bounded p)))).getD j
      (godelFull (universalClose (.bounded V0.B1))) = _
    rw [List.getD_map,List.getD_eq_getElem V0.basic V0.B1 hj,hjp]
  | compOf t p =>
    refine ⟨Nat.pair 1 (Nat.pair (godelTerm t) (godelBound p)),?_⟩
    simp only [v0AxiomCode,Nat.unpair_pair,Nat.one_ne_zero,if_false,compAxiomData_exact,
      decodeTerm_godel,decodeBound_godel,closeData_exact]

/-- No oracle or base enumeration hypothesis: the literal closed V0
    axioms have an explicit primitive recursive total listing. -/
theorem closedV0_godelEnumerable : GodelEnumerable (closedSeed V0.Axiom) := by
  have hpart : Partrec (fun n=>Part.some (v0AxiomCode n)) := v0AxiomCode_prim.to_comp.partrec
  obtain ⟨c,hc⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hpart)
  refine ⟨c,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨n,hn⟩:=v0AxiomCode_complete z hz
    exact ⟨n,by rw [hc]; change godelFull z ∈ Part.some (v0AxiomCode n); rw [hn]; exact Part.mem_some_iff.mpr rfl⟩
  · rintro ⟨n,hn⟩
    rw [hc] at hn
    obtain ⟨w,hw,he⟩:=v0AxiomCode_sound n
    have hh : godelFull z=v0AxiomCode n := Part.mem_some_iff.mp hn
    rw [godelFull_injective (hh.trans he)]
    exact hw

theorem computablePareto_semantic_presentation (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (x : ParetoParameter) (h : ComputableParetoReal x.val) :
    ∃ T : Theory,GodelEnumerable T ∧ semanticClosed T=semanticMixedPareto p q x := by
  obtain ⟨h₁,h₂⟩ := computable_complementary_cuts h
  exact ceCuts_semantic_presentation_relative_base p q x closedV0_godelEnumerable h₁ h₂

#print axioms compAxiomData_prim
#print axioms compAxiomData_exact
#print axioms v0AxiomCode_prim
#print axioms v0AxiomCode_sound
#print axioms v0AxiomCode_complete
#print axioms closedV0_godelEnumerable
#print axioms computablePareto_semantic_presentation
end
end ATG.GuardedResourcePrograms
