import GuardedModProgram

namespace ATG.GuardedPureMod
open ATG.GuardedResourcePrograms ATG.GuardedGateCompiler
open ATG.CoordinateResourcePrograms (Value getN getS getNS getSS numEnv strEnv primeWord primeWord_correct)
open ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.TwoSorted ATG.BoundedSelectorEval
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIITrace ATGPaperIIIModSyntax ATGPaperIIIModNative
noncomputable section

def constN : Nat→GProgram
  | 0=>.zero
  | k+1=>.add (constN k) .one

theorem constN_run (m : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (k : Nat) :
    run m H n X (constN k)=.num k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [constN,run,ih,getN,Nat.succ_eq_add_one]

theorem constN_pure (k : Nat) : Pure (constN k) := by
  induction k with
  | zero=>trivial
  | succ k ih=>exact ⟨ih,trivial⟩

def hostProgram (r X : GProgram) : GProgram :=
  .comp hostFormula (.consN r .nilN) (.consS X .nilS) (.add (.mul (constN 24) r) .one)

def elapsedProgram (r : GProgram) : GProgram := .add .one (.mul (constN 24) r)

def scanProgram (m : Nat) (r X : GProgram) : GProgram :=
  .nativePrefix (markedCode m) (elapsedProgram r) (hostProgram r X)

def pureModProgram (m : Nat) (r X : GProgram) : GProgram :=
  .comp (projectionFormula m) (.consN r .nilN) (.consS (scanProgram m r X) .nilS)
    (.add (.mul (.add r .one) (constN m)) .one)

theorem hostProgram_pure (r X : GProgram) (hr : Pure r) (hX : Pure X) :
    Pure (hostProgram r X) := by
  exact ⟨⟨hr,trivial⟩,⟨hX,trivial⟩,⟨⟨constN_pure 24,hr⟩,trivial⟩⟩

theorem scanProgram_pure (m : Nat) (r X : GProgram) (hr : Pure r) (hX : Pure X) :
    Pure (scanProgram m r X) := by
  exact ⟨⟨trivial,⟨constN_pure 24,hr⟩⟩,hostProgram_pure r X hr hX⟩

theorem pureModProgram_pure (m : Nat) (r X : GProgram) (hr : Pure r) (hX : Pure X) :
    Pure (pureModProgram m r X) := by
  exact ⟨⟨hr,trivial⟩,⟨scanProgram_pure m r X hr hX,trivial⟩,
    ⟨⟨⟨hr,trivial⟩,constN_pure m⟩,trivial⟩⟩

theorem hostProgram_run (m : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (r a : GProgram) :
    run m H n X (hostProgram r a)=.str
      (mark (host (getS (run m H n X a)) (getN (run m H n X r)))) := by
  unfold hostProgram
  simp only [run,constN_run,getN,getNS,getSS]
  congr 1
  exact comp_host_exact (numEnv (.nums [getN (run m H n X r)]))
    (strEnv (.strs [getS (run m H n X a)]))

theorem scanProgram_run (m q : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (r a : GProgram) :
    run m H n X (scanProgram q r a)=.str
      (guardedWord (markedCode q) (H n) (1+24*getN (run m H n X r))
        (mark (host (getS (run m H n X a)) (getN (run m H n X r))))) := by
  unfold scanProgram elapsedProgram
  simp only [run,constN_run,getN,hostProgram_run,getS]

theorem pureModProgram_run (m q : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (r a : GProgram)
    (hq : 0<q) (hguard : 1+24*getN (run m H n X r)≤H n) :
    run m H n X (pureModProgram q r a)=.str
      (primeWord q (getN (run m H n X r)) (getS (run m H n X a))) := by
  unfold pureModProgram
  simp only [run,constN_run,getN,getNS,getSS,scanProgram_run,getS]
  congr 1
  exact comp_projection_exact q _ _ _ hq hguard _ _ rfl rfl

/-- Literal old-language modular verifier gets the exact same result, in a
    term that has no full modular operation. -/
theorem pureModProgram_correct (m q : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (r a : GProgram)
    (hq : 0<q) (hguard : 1+24*getN (run m H n X r)≤H n) :
    ModLocal q (getN (run m H n X r)) (getS (run m H n X a))
      (getS (run m H n X (pureModProgram q r a))) := by
  rw [pureModProgram_run m q H n X r a hq hguard]
  exact (modFormula_semantics q _ _ _ hq).mp (primeWord_correct q _ _ hq)

#print axioms constN_run
#print axioms constN_pure
#print axioms hostProgram_pure
#print axioms scanProgram_pure
#print axioms pureModProgram_pure
#print axioms hostProgram_run
#print axioms scanProgram_run
#print axioms pureModProgram_run
#print axioms pureModProgram_correct
end
end ATG.GuardedPureMod
