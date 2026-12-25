import PaperIHardCommonCompiler

/-! Transport the actual chosen variable-code common compiler to its
coordinate standard native-prefix CNF, using only bounded acquisition
formulas and extensionality of canonical marked strings. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedModuloCompiler ATG.StandardV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.PrefixCNF PaperI.PrefixAcquire PaperI.PrefixRecord PaperI.PrefixInternal
open PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixAssignment
open PaperI.PrefixStandard PaperI.PrefixVerifier PaperI.PrefixAssemble
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 2000000

theorem compilerRows_eval (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) :
    evalTerm M n s (tableRows (free 4) (free 5) d 0)=rowsI M (n 5) d := by
  change V M n s 0 (tableRows (free 4) (free 5) d)=_
  simp only [tableRows,realRows,mval_plus,mval_times,mval_N,mval_spanE,val_free,Nat.zero_add,rowsI,realRowsI]

def compilerEmitTerm (j : Nat) : NTerm :=
  if j=0 then tableRows (free 4) (free 5) (formulaDepth (validNativeTraceFormula .search)) 0
  else if j=1 then .var 6 else .var 7

theorem compilerEmitEnv_term (M : Model) (n : NEnv M) (s : SEnv M) (j : Nat) :
    hardCompilerEmitEnv M n j=evalTerm M n s (compilerEmitTerm j) := by
  unfold hardCompilerEmitEnv compilerEmitTerm
  split
  · exact (compilerRows_eval M n s _).symm
  · split <;> rfl

def canonicalAt (S : SR) (hc : ∀ j i,Canon (S j i)) (i : Nat) : SEnv stdCanonical :=
  fun j=>⟨S j i,hc j i⟩

theorem standard_compilerTable_acq (R : NR) (S : SR) (hc : ∀ j i,Canon (S j i)) (i : Nat) :
    Eval stdModel (natAt R i)
      (push (hardCompilerTable stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)).val (strAt S i))
      (acqSpec (nativeTableFormula .search) (nativeTableBound .search)) := by
  have h:=(std_evalI _ _ _).mp (hardCompilerTable_acq stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i))
  have he : (fun j=>(push (hardCompilerTable stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i))
      (canonicalAt S hc i) j).val)=push (hardCompilerTable stdCanonical std_satisfies_V0 (natAt R i)
      (canonicalAt S hc i)).val (strAt S i) := by
    funext j;cases j <;> rfl
  rw [he] at h
  exact h

theorem standard_compilerEmitEnv (R : NR) (S : SR) (hc : ∀ j i,Canon (S j i)) (i : Nat) :
    hardCompilerEmitEnv stdCanonical (natAt R i)=hardCompilerEmitEnv stdModel (natAt R i) := by
  funext j
  rw [compilerEmitEnv_term stdCanonical _ (canonicalAt S hc i),compilerEmitEnv_term stdModel _ (strAt S i)]
  exact std_termI _ _ _

theorem standard_compilerRaw_acq (R : NR) (S : SR) (hc : ∀ j i,Canon (S j i)) (i : Nat) :
    Eval stdModel (hardCompilerEmitEnv stdModel (natAt R i))
      (push (hardCompilerRaw stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)).val
        (fun _=>(hardCompilerTable stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)).val))
      (acqSpec emitFormula emitBound) := by
  have h:=(std_evalI _ _ _).mp (hardCompilerRaw_acq stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i))
  rw [standard_compilerEmitEnv R S hc i] at h
  have he : (fun j=>(push (hardCompilerRaw stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i))
      (fun _=>hardCompilerTable stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)) j).val)=
      push (hardCompilerRaw stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)).val
        (fun _=>(hardCompilerTable stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)).val) := by
    funext j;cases j <;> rfl
  rw [he] at h
  exact h

theorem hardCompilerTable_coordinates (G : AdviceSeed) (n : NEnv (hull G)) (s : SEnv (hull G))
    (R : NR) (S : SR) (hc : ∀ j i,Canon (S j i))
    (hn : Nrep R=(emb G).nImage n) (hs : Srep S=(emb G).sImage s) :
    ∀ᶠ i in (U : Filter Nat),
      sr G (sName G (hardCompilerTable (hull G) (actual_satisfies_V0 G) n s)) i=
      (hardCompilerTable stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)).val := by
  let Z:=hardCompilerTable (hull G) (actual_satisfies_V0 G) n s
  have h:=acq_coordinates G (nativeTableFormula .search) (nativeTableBound .search) n s Z R S hn hs
    (hardCompilerTable_acq _ (actual_satisfies_V0 G) n s)
  apply h.mono
  intro i hi
  exact acquisition_unique _ _ _ _ _ _ (sr_canon G (sName G Z) i)
    (hardCompilerTable stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)).property hi
    (standard_compilerTable_acq R S hc i)

theorem hardCompilerRaw_coordinates (G : AdviceSeed) (n : NEnv (hull G)) (s : SEnv (hull G))
    (R : NR) (S : SR) (hc : ∀ j i,Canon (S j i))
    (hn : Nrep R=(emb G).nImage n) (hs : Srep S=(emb G).sImage s) :
    (emb G).str (hardCompilerRaw (hull G) (actual_satisfies_V0 G) n s)=
      ofStrings (fun i=>(hardCompilerRaw stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)).val) := by
  let Z:=hardCompilerTable (hull G) (actual_satisfies_V0 G) n s
  let V:=hardCompilerRaw (hull G) (actual_satisfies_V0 G) n s
  let e:=hardCompilerEmitEnv (hull G) n
  let E : NR:=fun j i=>hardCompilerEmitEnv stdModel (natAt R i) j
  let Zs : SEnv (hull G):=fun _=>Z
  let ZR : SR:=fun _ i=>sr G (sName G Z) i
  have hZ : Srep ZR=(emb G).sImage Zs := by funext j;exact sName_den G Z
  have he : Nrep E=(emb G).nImage e := by
    funext j
    have hh := eval_term_seq (compilerEmitTerm j) R S

    change ofSeq (E j)= (emb G).num (e j)
    have heStd : E j=(fun i=>evalTerm stdModel (natAt R i) (strAt S i) (compilerEmitTerm j)) := by
      funext i;exact compilerEmitEnv_term stdModel _ _ _
    rw [heStd,←hh,hn,hs]
    rw [←(emb G).term_preservation]
    exact congrArg (emb G).num (compilerEmitEnv_term _ n s j).symm
  have hr:=acq_coordinates G emitFormula emitBound e Zs V E ZR he hZ
    (hardCompilerRaw_acq _ (actual_satisfies_V0 G) n s)
  have htable:=hardCompilerTable_coordinates G n s R S hc hn hs
  change V.val=_
  rw [←sName_den G V]
  apply (str_seq_eq _ _).mpr
  apply (hr.and htable).mono
  rintro i ⟨hi,ht⟩
  have hn' : natAt E i=hardCompilerEmitEnv stdModel (natAt R i) := rfl
  have hs' : strAt ZR i=(fun _=>(hardCompilerTable stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)).val) := by
    funext j;exact ht
  rw [hn',hs'] at hi
  have hh:=acquisition_unique _ _ _ _ _ _ (sr_canon G (sName G V) i)
    (hardCompilerRaw stdCanonical std_satisfies_V0 (natAt R i) (canonicalAt S hc i)).property hi
    (standard_compilerRaw_acq R S hc i)
  exact hh

#print axioms compilerRows_eval
#print axioms compilerEmitEnv_term
#print axioms standard_compilerTable_acq
#print axioms standard_compilerEmitEnv
#print axioms standard_compilerRaw_acq
#print axioms hardCompilerTable_coordinates
#print axioms hardCompilerRaw_coordinates
end
end PaperI.HardNative
