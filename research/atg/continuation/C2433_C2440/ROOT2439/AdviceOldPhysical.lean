import AdviceOldBounded
import PaperIOrdinaryVerifier
import PaperIPrefixStandard

/-! Transfer the genuine historical bounded static, first-terminal, and
clock matrices to the actual full advice model. The hypothesis is
represented *physical data* satisfying these very same finite matrices
at standard coordinates; no target model truth or induction is presumed. -/
namespace ATG.AdviceNative2431
open ATG.TwoSorted ATG.StandardV0 ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.ActualDecisionSyntax PaperI.PrefixVerifier
open PaperI.OrdinaryVerifier PaperI.RankFormula PaperI.TerminalFormula PaperI.TransitionProof
open ATG.BinaryPVLiteralGrammar Filter
noncomputable section
set_option maxHeartbeats 2500000

def bitsEnv {U : Ultrafilter Nat} (s : Nat → SR U) (m : Nat) : SEnv listModel :=
  fun i => ((s i).val m).bits

theorem bounded_list_coord (U : Ultrafilter Nat) (p : Formula) (r : Nat → NR U) (s : Nat → SR U) :
    Eval (oldModel U) (oldN U r) (oldS U s) p ↔
      (∀ᶠ m in (U : Filter Nat), Eval listModel (stdN r m) (bitsEnv s m) p) := by
  rw [bounded_coord]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall (fun m => PaperI.PrefixStandard.std_evalI _ _ p)

def nrConst (U : Ultrafilter Nat) (c : Nat) : NR U := ⟨fun _ => c,small_const U c⟩
def nm {U : Ultrafilter Nat} (r : NR U) : OldNum U := oldNumMk U r.val r.property
def sm {U : Ultrafilter Nat} (s : SR U) : HCar U := (fullHull U).qmk s.val s.property

theorem old_valid_of_physical (U : Ultrafilter Nat) (E R : SR U) (q b : NR U)
    (h : ∀ᶠ m in (U : Filter Nat), Eval listModel
      (bodyEnv (q.val m) (b.val m))
      (fun i => if i=0 then (E.val m).bits else (R.val m).bits)
      (staticFormula .decision)) :
    ValidDecCodeI (oldModel U) (sm E) := by
  refine ⟨nm q,nm b,sm R,?_⟩
  let n := fun i => if i=0 then q else b
  let s := fun i => if i=0 then E else R
  have hn : oldN U n = (fun i => if i=0 then nm q else nm b) := by
    funext i; by_cases hi : i=0 <;> simp [n,oldN,nm,hi]
  have hs : oldS U s = (fun i => if i=0 then sm E else sm R) := by
    funext i; by_cases hi : i=0 <;> simp [s,oldS,sm,hi]
  rw [←hn,←hs,bounded_list_coord]
  exact h.mono (fun m h => by
    have he : stdN n m = bodyEnv (q.val m) (b.val m) := by
      funext i; by_cases hi : i=0 <;> simp [stdN,n,bodyEnv,hi]
    have hf : bitsEnv s m = (fun i => if i=0 then (E.val m).bits else (R.val m).bits) := by
      funext i; by_cases hi : i=0 <;> simp [bitsEnv,s,hi]
    rwa [he,hf])

def termN {U : Ultrafilter Nat} (q b n t : NR U) : Nat → NR U :=
  fun i => if i=0 then q else if i=1 then b else if i=2 then n else t
def termS {U : Ultrafilter Nat} (E F Z : SR U) : Nat → SR U :=
  fun i => if i=0 then E else if i=1 then Z else F

theorem termN_model (U : Ultrafilter Nat) (q b n t : NR U) :
    oldN U (termN q b n t) = terminalNums (oldModel U) (nm q) (nm b) (nm n) (nm t) := by
  funext i
  unfold oldN termN terminalNums nm
  by_cases h0 : i=0
  · simp [h0]
  · by_cases h1 : i=1
    · simp [h0,h1]
    · by_cases h2 : i=2 <;> simp [h0,h1,h2]
theorem termS_model (U : Ultrafilter Nat) (E F Z : SR U) :
    oldS U (termS E F Z) = terminalStrings (oldModel U) (sm E) (sm F) (sm Z) := by
  funext i
  unfold oldS termS terminalStrings sm
  by_cases h0 : i=0
  · simp [h0]
  · by_cases h1 : i=1 <;> simp [h0,h1]
theorem termN_standard {U : Ultrafilter Nat} (q b n t : NR U) (m : Nat) :
    stdN (termN q b n t) m = dynamicEnv (q.val m) (b.val m) (n.val m) (t.val m) := by
  funext i
  unfold stdN termN dynamicEnv
  by_cases h0 : i=0
  · simp [h0]
  · by_cases h1 : i=1
    · simp [h0,h1]
    · by_cases h2 : i=2 <;> simp [h0,h1,h2]
theorem termS_standard {U : Ultrafilter Nat} (E F Z : SR U) (m : Nat) :
    bitsEnv (termS E F Z) m = traceStrings ((E.val m).bits) ((Z.val m).bits) ((F.val m).bits) := by
  funext i
  unfold bitsEnv termS traceStrings
  by_cases h0 : i=0
  · simp [h0]
  · by_cases h1 : i=1 <;> simp [h0,h1]

theorem terminal_matrix (U : Ultrafilter Nat) (v : Bool) (E F Z : SR U) (q b n t : NR U) :
    Eval (oldModel U) (terminalNums (oldModel U) (nm q) (nm b) (nm n) (nm t))
      (terminalStrings (oldModel U) (sm E) (sm F) (sm Z)) (firstRecord v) ↔
    (∀ᶠ m in (U : Filter Nat), Eval listModel
      (dynamicEnv (q.val m) (b.val m) (n.val m) (t.val m))
      (traceStrings ((E.val m).bits) ((Z.val m).bits) ((F.val m).bits)) (firstRecord v)) := by
  rw [←termN_model,←termS_model,bounded_list_coord]
  exact Filter.eventually_congr (Filter.Eventually.of_forall (fun m => by rw [termN_standard,termS_standard]))

def plusTwo {U : Ultrafilter Nat} (n : NR U) : NR U :=
  ⟨fun m => n.val m+2,small_add U n.property (small_const U 2)⟩

theorem nv_two_eq (U : Ultrafilter Nat) :
    ATGPaperIIIV0Arith.nv (oldModel U) 2 = nm (nrConst U 2) := by
  change (oldModel U).add ((oldModel U).add (oldModel U).zero (oldModel U).one) (oldModel U).one = _
  have h : (oldModel U).add (oldModel U).zero (oldModel U).one = (oldModel U).one := add_coord U (nrConst U 0) (nrConst U 1)
  rw [h]
  exact add_coord U (nrConst U 1) (nrConst U 1)

theorem clock_matrix (U : Ultrafilter Nat) (W : SR U) (n t d : NR U) :
    Eval (oldModel U) (clockNums (oldModel U) (nm n) (nm t) (nm d))
      (fun _ => sm W) clockFormula ↔
    (∀ᶠ m in (U : Filter Nat),
      PaperI.Native.checkPackedClock (n.val m+2) (t.val m) (d.val m) ((W.val m).bits)=true) := by
  let r : Nat → NR U := fun i => if i=0 then plusTwo n else if i=1 then t else d
  have hn : oldN U r = clockNums (oldModel U) (nm n) (nm t) (nm d) := by
    funext i
    by_cases h0 : i=0
    · simp only [clockNums,h0,if_true,r,oldN,nv_two_eq]
      exact (add_coord U n (nrConst U 2)).symm
    · by_cases h1 : i=1 <;> simp [clockNums,r,oldN,nm,h0,h1]
  rw [←hn,show (fun _ => sm W) = oldS U (fun _ => W) from rfl,bounded_list_coord]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall (fun m => by
    have he : stdN r m = clockEnv (n.val m+2) (t.val m) (d.val m) := by
      funext i
      by_cases h0 : i=0
      · simp [stdN,r,plusTwo,clockEnv,h0]
      · by_cases h1 : i=1 <;> simp [stdN,r,clockEnv,h0,h1]
    rw [he]
    exact clockFormula_checker _ _ _ _)

theorem clocked_terminal_of_physical (U : Ultrafilter Nat) (v : Bool) (E F Z W : SR U)
    (q b n t d : NR U)
    (htrace : ∀ᶠ m in (U : Filter Nat), Eval listModel
      (dynamicEnv (q.val m) (b.val m) (n.val m) (t.val m))
      (traceStrings ((E.val m).bits) ((Z.val m).bits) ((F.val m).bits)) (firstRecord v))
    (hclock : ∀ᶠ m in (U : Filter Nat),
      PaperI.Native.checkPackedClock (n.val m+2) (t.val m) (d.val m) ((W.val m).bits)=true) :
    ClockedTerminalI (oldModel U) v (sm E) (sm F) (nm d) :=
  ⟨nm t,nm q,nm b,nm n,sm Z,sm W,(terminal_matrix U v E F Z q b n t).mpr htrace,
    (clock_matrix U W n t d).mpr hclock⟩

#print axioms bounded_list_coord
#print axioms old_valid_of_physical
#print axioms terminal_matrix
#print axioms clock_matrix
#print axioms clocked_terminal_of_physical
end
end ATG.AdviceNative2431
