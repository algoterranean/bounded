import PaperIIIModSyntax
import MonotoneTV0
import PaperIIIModEntail

namespace ATGPaperIIIModTheory
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.StandardV0
open ATG.BoundedCanonicalTransfer
open ATGPaperIIIModSyntax PaperI.NativeFormula
noncomputable section

def modMatrix (m : Nat) : Formula :=
  subBound NTerm.var (fun i=>if i=0 then 1 else 0) (modFormula m)

def modBound (m : Nat) : NTerm :=
  .add (.mul (.add (.var 0) .one) (natTerm m)) .one

def MOD (m : Nat) : FullFormula := .someS (.bounded (modMatrix m))

theorem modFormula_scoped (m : Nat) : formulaScoped 1 2 (modFormula m) := by
  simp [modFormula,addr,nextRel,formulaScoped,termScoped,
    all,existsN,free,len,eq,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,natTerm_scoped]

theorem stdModel_listModel : stdModel=listModel := by
  rfl

theorem matrix_semantics (m : Nat) (hm : 0<m) (n : NEnv stdModel) (s : SEnv stdModel) :
    Eval stdModel n s (modMatrix m) ↔ ModLocal m (n 0) (s 1) (s 0) := by
  change Eval listModel n s (modMatrix m) ↔ ModLocal m (n 0) (s 1) (s 0)
  rw [modMatrix,eval_subBound]
  rw [formula_local (M:=listModel) (modFormula m) (modFormula_scoped m)
    (n':=fun _=>n 0) (s':=fun i=>if i=0 then s 1 else s 0)]
  · exact modFormula_semantics m (n 0) (s 1) (s 0) hm
  · intro j hj
    have h : j=0 := by omega
    subst j; rfl
  · intro j hj
    have h : j=0 ∨ j=1 := by omega
    rcases h with rfl|rfl <;> rfl

def residueValue (m : Nat) (X : List Bool) : Nat→Nat
  | 0=>0
  | i+1=>(residueValue m X i+ATGPaperIIITrace.bitNat (X.getD i false))%m

theorem prefix_exists (m r : Nat) (X : List Bool) (hm : 0<m) :
    Nonempty (ATGPaperIIITrace.Prefix m r (inputBits X r)) := by
  have hf : ∀ i, residueValue m X i<m := by
    intro i
    cases i with
    | zero => exact hm
    | succ i => exact Nat.mod_lt _ hm
  exact ⟨⟨fun i=>⟨residueValue m X i.val,hf i.val⟩,rfl,fun i=>rfl⟩⟩

theorem rowWord_canon {m r : Nat} {X : List Bool}
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r)) : Canon (rowWord P) := by
  right
  simp [rowWord,PaperI.Native.mark,List.getLast?_append]

theorem standard_MOD_total (m : Nat) (hm : 0<m) :
    StandardWitness (modMatrix m) (modBound m) := by
  intro n s hs
  obtain ⟨P⟩ := prefix_exists m (n 0) (s 0) hm
  let Z := rowWord P
  refine ⟨Z,rowWord_canon P,?_,?_⟩
  · rw [rowWord_shape]
    change ((show Nat from n 0)+1)*m+1 ≤ (show Nat from evalTerm listModel n s (modBound m))
    simp [modBound,evalTerm,listModel,eval_natTerm_expanded]
  · exact (matrix_semantics m hm n (push Z s)).mpr (rowWord_good P hm)

theorem cut_MOD_total (m : Nat) (hm : 0<m) : CutWitness (modMatrix m) (modBound m) :=
  bounded_witness_transfer _ _ (standard_MOD_total m hm)

theorem cut_MOD_holds (m : Nat) (hm : 0<m) (n : NEnv canonicalCut) (s : SEnv canonicalCut) :
    Holds canonicalCut n s (MOD m) := by
  obtain ⟨Z,_,h⟩ := cut_MOD_total m hm n s
  exact ⟨Z,h⟩

theorem std_MOD_holds (m : Nat) (hm : 0<m) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s (MOD m) := by
  obtain ⟨t,hc,_,h⟩ := standard_MOD_total m hm (stdInclusion.nImage n) (stdInclusion.sImage s)
    (fun j=>(s j).property)
  let Z : stdCanonical.Str := ⟨t,hc⟩
  refine ⟨Z,?_⟩
  apply (std_absoluteness (modMatrix m) n (push Z s)).mpr
  have he : stdInclusion.sImage (push Z s)=push t (stdInclusion.sImage s) := by
    funext j
    cases j <;> rfl
  rwa [he]

def TV0PlusMod (p : FullFormula) : Prop :=
  ATG.MonotoneTV0.TV0Axiom p ∨ ∃ m,0<m ∧ p=MOD m

theorem cut_satisfies_TV0PlusMod : Satisfies canonicalCut TV0PlusMod := by
  intro p hp n s
  rcases hp with h | ⟨m,hm,rfl⟩
  · exact ATG.MonotoneTV0.cut_satisfies_TV0 p h n s
  · exact cut_MOD_holds m hm n s

theorem std_satisfies_TV0PlusMod : Satisfies stdCanonical TV0PlusMod := by
  intro p hp n s
  rcases hp with h | ⟨m,hm,rfl⟩
  · exact ATG.MonotoneTV0.std_satisfies_TV0 p h n s
  · exact std_MOD_holds m hm n s

theorem canonical_trueBounded : ATGPaperIIIModEntail.TrueBounded canonicalCut := by
  classical
  open ATG.NonstandardArithmetic in
  intro p hp n s
  let nr : NR := fun j => Classical.choose (ATG.NonstandardArithmetic.exists_seq (n j).val)
  have hn : Nrep nr=canonicalInclusion.nImage n :=
    funext fun j=>Classical.choose_spec (ATG.NonstandardArithmetic.exists_seq (n j).val)
  obtain ⟨sr,hs,hcanon⟩ := canonical_reps s
  apply (canonical_absoluteness p n s).mpr
  have he := (bounded_los p nr sr).mpr
    (Filter.Eventually.of_forall fun i=>show Eval stdModel (natAt nr i) (strAt sr i) p from
      hp (natAt nr i) (strAt sr i))
  rw [hn,hs] at he
  exact he

theorem standard_trueBounded : ATGPaperIIIModEntail.TrueBounded stdCanonical := by
  intro p hp n s
  exact (std_absoluteness p n s).mpr (hp (stdInclusion.nImage n) (stdInclusion.sImage s))

theorem canonical_base : Satisfies canonicalCut ATGPaperIIIModEntail.BaseAxiom := by
  intro p hp n s
  rcases hp with h|h
  · exact canonicalCut_satisfies_V0 p h n s
  · exact (ATGPaperIIIModEntail.bounded_true_satisfies canonicalCut).mpr canonical_trueBounded p h n s

theorem mod_sentence_same (m : Nat) : MOD m=ATGPaperIIIModEntail.modal m := by rfl

end
end ATGPaperIIIModTheory
#print axioms ATGPaperIIIModTheory.modFormula_scoped
#print axioms ATGPaperIIIModTheory.stdModel_listModel
#print axioms ATGPaperIIIModTheory.matrix_semantics
#print axioms ATGPaperIIIModTheory.prefix_exists
#print axioms ATGPaperIIIModTheory.rowWord_canon
#print axioms ATGPaperIIIModTheory.standard_MOD_total
#print axioms ATGPaperIIIModTheory.cut_MOD_total
#print axioms ATGPaperIIIModTheory.cut_MOD_holds
#print axioms ATGPaperIIIModTheory.std_MOD_holds
#print axioms ATGPaperIIIModTheory.cut_satisfies_TV0PlusMod
#print axioms ATGPaperIIIModTheory.std_satisfies_TV0PlusMod
#print axioms ATGPaperIIIModTheory.canonical_trueBounded
#print axioms ATGPaperIIIModTheory.standard_trueBounded
#print axioms ATGPaperIIIModTheory.canonical_base
#print axioms ATGPaperIIIModTheory.mod_sentence_same
