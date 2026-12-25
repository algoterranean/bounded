import GuardedAdviceModStep
import GuardedFixedScanner

/-! Actual represented zero, successor, and truncation of the omitted
modulo prefix in the advice-resource hull. No full modulo-q oracle
or unbounded choice is named. -/
namespace ATG.GuardedAdviceModClosure
open ATG.GuardedAdviceModStep ATG.GuardedAdviceHull ATG.GuardedAdviceSeedModel
open ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding
open ATG.GuardedResourcePrograms (fixedWord fixedWord_run)
open ATG.CoordinateResourcePrograms (Value getN getS getNS getSS numEnv strEnv primeWord primeWord_correct primeWord_canon)
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.BoundedSelectorEval
open PaperI.Native PaperI.NativeFormula ATGPaperIIIModSyntax ATGPaperIIIModTheory
open ATG.GuardedPureMod (comp_trim_bit)
set_option linter.unusedSimpArgs false
noncomputable section

theorem next_scoped (q : Nat) : formulaScoped 2 2 (nextFormula q) := by
  simp [nextFormula,formulaScoped,termScoped,addr,nextRel,PaperI.NativeFormula.or,PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,eq,lt,
    bit,existsN,free,add,mul,succ,one,zero,numeral,natTerm_scoped]
theorem trunc_scoped (q : Nat) : formulaScoped 2 1 (truncFormula q) := by
  simp [truncFormula,formulaScoped,termScoped,PaperI.NativeFormula.or,PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,eq,lt,
    bit,existsN,free,add,mul,succ,one,zero,numeral,natTerm_scoped]

def nextProg (q : Nat) (t X Z : AProgram) : AProgram :=
  .comp (nextFormula q) (.consN t .nilN) (.consS X (.consS Z .nilS))
    (.add (.mul (.add (.add t .one) .one) (liftG (GuardedAdviceEncoding.constN q))) .one)
def truncProg (q : Nat) (t Z : AProgram) : AProgram :=
  .comp (truncFormula q) (.consN t .nilN) (.consS Z .nilS)
    (.add (.mul (.add t .one) (liftG (GuardedAdviceEncoding.constN q))) .one)

theorem nextProg_run (G : AdviceSeed) (q : Nat) (t X Z : AProgram) (i : Nat) :
    sr G (nextProg q t X Z) i=nextWord q (nr G t i) (sr G X i) (sr G Z i) := by
  unfold sr nr execute nextProg nextWord
  simp only [runA,liftG_run,GuardedAdviceEncoding.constN_run,getN,getS,getNS,getSS]
  apply canon_ext (trim_canon _) (trim_canon _)
  intro u
  by_cases h:u<(getN (runA G.m G.cap (G.host i) (G.input i) (G.advice i) t)+2)*q+1
  · refine (comp_trim_bit _ _ _ _ _ h).trans (Iff.trans ?_ (comp_trim_bit _ _ _ _ _ h).symm)
    apply formula_local (nextFormula q) (next_scoped q)
    · intro j hj
      have h' : j=0∨j=1 := by omega
      rcases h' with rfl|rfl <;> rfl
    · intro j hj
      have h' : j=0∨j=1 := by omega
      rcases h' with rfl|rfl <;> rfl
  · constructor
    · intro hb
      exact (h ((rawBit_lt hb).trans_le ((trim_length _).trans_eq (comp_length _ _ _ _)))).elim
    · intro hb
      exact (h ((rawBit_lt hb).trans_le ((trim_length _).trans_eq (comp_length _ _ _ _)))).elim

theorem truncProg_run (G : AdviceSeed) (q : Nat) (t Z : AProgram) (i : Nat) :
    sr G (truncProg q t Z) i=truncWord q (nr G t i) (sr G Z i) := by
  unfold sr nr execute truncProg truncWord
  simp only [runA,liftG_run,GuardedAdviceEncoding.constN_run,getN,getS,getNS,getSS]
  apply canon_ext (trim_canon _) (trim_canon _)
  intro u
  by_cases h:u<(getN (runA G.m G.cap (G.host i) (G.input i) (G.advice i) t)+1)*q+1
  · refine (comp_trim_bit _ _ _ _ _ h).trans (Iff.trans ?_ (comp_trim_bit _ _ _ _ _ h).symm)
    apply formula_local (truncFormula q) (trunc_scoped q)
    · intro j hj
      have h' : j=0∨j=1 := by omega
      rcases h' with rfl|rfl <;> rfl
    · intro j hj
      have h' : j=0 := by omega
      subst j
      rfl
  · constructor
    · intro hb
      exact (h ((rawBit_lt hb).trans_le ((trim_length _).trans_eq (comp_length _ _ _ _)))).elim
    · intro hb
      exact (h ((rawBit_lt hb).trans_le ((trim_length _).trans_eq (comp_length _ _ _ _)))).elim

def MPrefix (G : AdviceSeed) (q : Nat) (t : (hull G).Num) :=
  Holds (hull G) (fun _=>t) (fun _=>inputStr G) (MOD q)

theorem prefix_los (G : AdviceSeed) (q : Nat) (hq : 0<q) (t : (hull G).Num)
    (Z : (hull G).Str) :
    Eval (hull G) (fun _=>t) (push Z (fun _=>inputStr G)) (modMatrix q) ↔
    ∀ᶠ i in (U : Filter Nat),ModLocal q (nr G (nName G t) i) (trim (G.input i)) (sr G (sName G Z) i) := by
  rw [actual_absolute]
  let nr' : NR := fun _ i=>nr G (nName G t) i
  let sr' : SR := push (sr G (sName G Z)) (fun _ i=>trim (G.input i))
  have hn : Nrep nr'=(emb G).nImage (fun _=>t) := by funext j;exact nName_den G t
  have hs : Srep sr'=(emb G).sImage (push Z (fun _=>inputStr G)) := by
    funext j
    cases j with
    | zero=>exact sName_den G Z
    | succ j=>rfl
  rw [←hn,←hs,bounded_los]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i=>matrix_semantics q hq _ _)

theorem named_nr_equiv (G : AdviceSeed) (t : AProgram) :
    ∀ᶠ i in (U : Filter Nat),nr G (nName G (namedNum G t)) i=nr G t i :=
  (seq_eq _ _).mp (nName_den G (namedNum G t))

theorem named_sr_equiv (G : AdviceSeed) (t : AProgram) :
    ∀ᶠ i in (U : Filter Nat),sr G (sName G (namedStr G t)) i=sr G t i :=
  (str_seq_eq _ _).mp (sName_den G (namedStr G t))

theorem next_represented (G : AdviceSeed) (q : Nat) (hq : 0<q) (t : (hull G).Num)
    (h : MPrefix G q t) : MPrefix G q ((hull G).add t (hull G).one) := by
  obtain ⟨Z,hZ⟩ := h
  let w := nextProg q (nName G t) .input (sName G Z)
  let V := namedStr G w
  refine ⟨V,(prefix_los G q hq _ V).mpr ?_⟩
  have h0 := (prefix_los G q hq _ _).mp hZ
  have h1 := named_sr_equiv G w
  have hn : ∀ᶠ i in (U : Filter Nat), nr G (nName G ((hull G).add t (hull G).one)) i=nr G (nName G t) i+1 := by
    apply (seq_eq _ _).mp
    change nDen G (nName G ((hull G).add t (hull G).one))=ofSeq _
    rw [nName_den]
    change ambient.add t.val ambient.one=ofSeq _
    rw [←nName_den G t]
    exact addM_seq _ (fun _=>1)
  apply ((h0.and h1).and hn).mono
  intro i hi
  rw [hi.2,hi.1.2,nextProg_run]
  exact nextWord_correct hq hi.1.1

theorem trunc_represented (G : AdviceSeed) (q : Nat) (hq : 0<q) (t s : (hull G).Num)
    (ht : (hull G).le t s) (h : MPrefix G q s) : MPrefix G q t := by
  obtain ⟨Z,hZ⟩ := h
  let w := truncProg q (nName G t) (sName G Z)
  let V := namedStr G w
  refine ⟨V,(prefix_los G q hq _ V).mpr ?_⟩
  have h0 := (prefix_los G q hq _ _).mp hZ
  have h1 := named_sr_equiv G w
  have hn : ∀ᶠ i in (U : Filter Nat), nr G (nName G t) i≤nr G (nName G s) i := by
    apply (leM_seq _ _).mp
    rw [←show nDen G (nName G t)=ofSeq (nr G (nName G t)) from rfl,
      ←show nDen G (nName G s)=ofSeq (nr G (nName G s)) from rfl,nName_den,nName_den]
    exact ht
  apply ((h0.and h1).and hn).mono
  intro i hi
  rw [hi.1.2,truncProg_run]
  exact truncWord_correct hq hi.2 hi.1.1

theorem zero_represented (G : AdviceSeed) (q : Nat) (hq : 0<q) :
    MPrefix G q (hull G).zero := by
  let W := primeWord q 0 []
  let w := liftG (fixedWord W)
  let V := namedStr G w
  refine ⟨V,(prefix_los G q hq _ V).mpr ?_⟩
  have hz : ∀ᶠ i in (U : Filter Nat),nr G (nName G (hull G).zero) i=0 := by
    apply (seq_eq _ _).mp
    change nDen G (nName G (hull G).zero)=ofSeq _
    rw [nName_den]
    rfl
  apply (hz.and (named_sr_equiv G w)).mono
  intro i hi
  rw [hi.1,hi.2]
  have he : sr G w i=W := by
    unfold sr execute w
    rw [liftG_run,fixedWord_run _ _ _ _ _ (primeWord_canon _ _ _)]
  rw [he]
  have hstd := (modFormula_semantics q 0 [] W hq).mp (primeWord_correct q 0 [] hq)
  exact ⟨hstd.1,hstd.2.1,hstd.2.2.1,hstd.2.2.2.1,fun i hi=>False.elim (Nat.not_lt_zero _ hi)⟩

#print axioms next_scoped
#print axioms trunc_scoped
#print axioms nextProg_run
#print axioms truncProg_run
#print axioms prefix_los
#print axioms named_nr_equiv
#print axioms named_sr_equiv
#print axioms next_represented
#print axioms trunc_represented
#print axioms zero_represented
end
end ATG.GuardedAdviceModClosure
