import PaperIHardCompilerCoordinates

/-! Common native prefix capacities are literal old-language polynomials
in the actual q,b,n,t and known marked code/input lengths. The same
terms give the chosen raw coordinate family, for variable hard code. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedModuloCompiler
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.PrefixCNF PaperI.PrefixAcquire PaperI.PrefixRecord PaperI.PrefixInternal
open PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixAssignment PaperI.PrefixAssemble
open PaperI.PrefixStandard PaperI.PrefixVerifier PaperI.PrefixGeneric PaperI.PrefixBudget
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def hardWTerm : NTerm :=
  (succ (add dynRankSize (mul (succ dynT) (dynRowSize .search)))) 0
def hardSTerm : NTerm :=
  .add (.add (.add (.add (.add (.add (.add (cpNat 2) (.var 0)) (.var 1)) (.var 2)) (.var 3))
    (.length 0)) (.length 2)) hardWTerm
def hardBTerm : NTerm := cpPow hardSTerm (fanDegree (validNativeTraceFormula .search))
def hardSpanTerm : NTerm := cpPow (.add hardBTerm .one) (formulaDepth (validNativeTraceFormula .search))
def hardUTerm : NTerm := .add (.add (.add hardWTerm hardSpanTerm) hardBTerm) (cpNat 8)
def hardNameTerm : NTerm := .add (.add hardUTerm (cpNat 2)) (.mul hardUTerm hardUTerm)
def hardLTerm : NTerm :=
  .add (.add (.add (cpNat 5) hardNameTerm)
    (.add (.mul hardUTerm (.add hardNameTerm (cpNat 3)))
      (.mul hardUTerm (.mul hardUTerm hardUTerm)))) (cpNat 6)
def hardDTerm : NTerm := .add (.add hardLTerm hardNameTerm) hardUTerm

def hardArgsTerm (i : Nat) : NTerm :=
  if i<4 then .var i else if i=4 then hardWTerm else if i=5 then hardBTerm else if i=6 then hardLTerm else hardDTerm
def hardArgs (M : Model) (ν : NEnv M) (s : SEnv M) : NEnv M :=
  fun i=>evalTerm M ν s (hardArgsTerm i)

theorem hardArgs_common (M : Model) (ν : NEnv M) (s : SEnv M) :
    let n:=hardArgs M ν s
    let W:=evalTerm M ν s hardWTerm
    let S:=evalTerm M ν s hardSTerm
    let B:=mpow M S (fanDegree (validNativeTraceFormula .search))
    let d:=formulaDepth (validNativeTraceFormula .search)
    n 0=ν 0∧n 1=ν 1∧n 2=ν 2∧n 3=ν 3∧n 4=W∧n 5=B∧
      n 6=commonLen M (commonU M W B d)∧n 7=commonD M (commonU M W B d) := by
  dsimp only
  simp only [hardArgs,hardArgsTerm]
  norm_num only [Nat.reduceLT,Nat.reduceEqDiff,if_true,if_false]
  simp only [hardBTerm,hardLTerm,hardDTerm,hardNameTerm,hardUTerm,hardSpanTerm,
    evalTerm,cpNat_eval,cpPow_eval,commonD,commonLen,commonU,commonName,mspan,suc,recordBodyI,prefixBoundI]
  all_goals trivial

theorem hardArgs_coords (G : AdviceSeed) (ν : NEnv (hull G)) (s : SEnv (hull G)) (R : NR) (S : SR)
    (hn : Nrep R=(emb G).nImage ν) (hs : Srep S=(emb G).sImage s) :
    Nrep (fun j i=>hardArgs stdModel (natAt R i) (strAt S i) j)=
      (emb G).nImage (hardArgs (hull G) ν s) := by
  funext j
  change ofSeq _=(emb G).num (evalTerm (hull G) ν s (hardArgsTerm j))
  rw [(emb G).term_preservation,←hn,←hs,eval_term_seq]
  rfl

theorem hardArgs_well (M : Model) (H : Satisfies M V0.Axiom) (ν : NEnv M) (s : SEnv M)
    (hν : ∀ i,ν i=ν (min i 3)) (hs : ∀ i,M.length (s i)=M.length (s 0)∨
        M.length (s i)=M.length (s 2)∨M.length (s i)=M.zero) :
    let n:=hardArgs M ν s
    let p:=validNativeTraceFormula .search
    MWell (n 4) (n 5) (formulaDepth p) (expandM M (fun i=>n (min i 3)) (n 4) s p) := by
  dsimp only
  let F:=basic_facts M H s
  let W:=evalTerm M ν s hardWTerm
  let S:=evalTerm M ν s hardSTerm
  let n:=hardArgs M ν s
  have hc:=hardArgs_common M ν s
  dsimp only at hc
  have hn : (fun i=>n (min i 3))=ν := by
    funext i
    rw [hν i]
    by_cases hi:i<3
    · interval_cases i <;> first | exact hc.1 | exact hc.2.1 | exact hc.2.2.1
    · rw [Nat.min_eq_right (by omega : (3 : Nat) ≤ i)]
      exact hc.2.2.2.1
  have hb : ∀ a b : M.Num,M.le a (M.add a b) ∧ M.le b (M.add a b) := by
    intro a b
    refine ⟨F.B8 _ _,?_⟩
    rw [add_comm F H s];exact F.B8 _ _
  have hc0 : M.le (nv M 2) S ∧ M.le (ν 0) S ∧ M.le (ν 1) S ∧ M.le (ν 2) S∧
      M.le (ν 3) S ∧ M.le (M.length (s 0)) S ∧ M.le (M.length (s 2)) S ∧ M.le W S := by
    let a0:=M.add (nv M 2) (ν 0)
    let a1:=M.add a0 (ν 1)
    let a2:=M.add a1 (ν 2)
    let a3:=M.add a2 (ν 3)
    let a4:=M.add a3 (M.length (s 0))
    let a5:=M.add a4 (M.length (s 2))
    have eS:S=M.add a5 W := by
      unfold S hardSTerm a5 a4 a3 a2 a1 a0
      simp only [evalTerm,cpNat_eval,W]
    have t (a b c : M.Num) (ha : M.le a b) (hb' : M.le b c) : M.le a c := le_trans F H s _ _ _ ha hb'
    have h5:M.le a5 S := eS.symm ▸ (hb _ _).1
    have h4:M.le a4 S := t _ _ _ (hb _ _).1 h5
    have h3:M.le a3 S := t _ _ _ (hb _ _).1 h4
    have h2:M.le a2 S := t _ _ _ (hb _ _).1 h3
    have h1:M.le a1 S := t _ _ _ (hb _ _).1 h2
    have h0:M.le a0 S := t _ _ _ (hb _ _).1 h1
    exact ⟨t _ _ _ (hb _ _).1 h0,t _ _ _ (hb _ _).2 h0,t _ _ _ (hb _ _).2 h1,
      t _ _ _ (hb _ _).2 h2,t _ _ _ (hb _ _).2 h3,t _ _ _ (hb _ _).2 h4,
      t _ _ _ (hb _ _).2 h5,eS.symm ▸ (hb _ _).2⟩
  have hv : ∀ i,M.le (ν i) S := by
    intro i;rw [hν i]
    by_cases hi:i<3
    · interval_cases i <;> first | exact hc0.2.1 | exact hc0.2.2.1 | exact hc0.2.2.2.1
    · rw [Nat.min_eq_right (by omega : (3 : Nat) ≤ i)];exact hc0.2.2.2.2.1
  have hl : ∀ i,M.le (M.length (s i)) S := by
    intro i
    rcases hs i with hh|hh|hh
    · rw [hh];exact hc0.2.2.2.2.2.1
    · rw [hh];exact hc0.2.2.2.2.2.2.1
    · rw [hh];exact F.B9 _
  change MWell (n 4) (n 5) _ (expandM M (fun i=>n (min i 3)) (n 4) s _)
  have hW : n 4=W := hc.2.2.2.2.1
  have hB : n 5=mpow M S (fanDegree (validNativeTraceFormula .search)) := hc.2.2.2.2.2.1
  rw [hn,hW,hB]
  exact expandM_wellI F H s S W ν hc0.1 hc0.2.2.2.2.2.2.2 hv hl _

#print axioms hardArgs_common
#print axioms hardArgs_coords
#print axioms hardArgs_well
end
end PaperI.HardNative
