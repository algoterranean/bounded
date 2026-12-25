import PaperIHardOutputRecord
import PaperIOrdinaryPointwise

/-! Literal syntax for supplied failure on a legal marked native search
table, with the actual pair grammar and independent captured output.
Explicit F,a,O projections are constrained by bounded bit formulas. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.PrefixVerifier PaperI.OrdinaryVerifier
open ATG.PaperII
noncomputable section
set_option maxHeartbeats 1000000

def clockE : Nat→E→E
  | 0,_=>one
  | d+1,n=>mul (add n (numeral 2)) (clockE d n)

/-- Context E,Z,F,O,Y,a; numerical q,b,n,T,l,m. Exact raw Y length is
2*n+1+m (before the unique physical marker). -/
def pairRecord : Formula :=
  let n:=dynN
  let m:=free 5
  let off:=succ n
  let tail:=add off n
  let endY:=add tail m
  (NativeFormula.and (eq (len 2) (succ n))
    (NativeFormula.and (bit n 2)
    (NativeFormula.and (eq (len 5) (succ m))
    (NativeFormula.and (bit m 5)
    (NativeFormula.and (eq (len 4) (succ endY))
    (NativeFormula.and (bit endY 4)
    (NativeFormula.and (NativeFormula.not (bit n 4))
    (NativeFormula.and
      (all n fun i=>imp (lt i n) (NativeFormula.and (bit i 4)
        (NativeFormula.iff (bit i 2) (bit (add off i) 4))))
      (all m fun i=>imp (lt i m) (NativeFormula.iff (bit i 5) (bit (add tail i) 4))))))))))) 0

def verifyingPair : Formula :=
  .and pairRecord (subBound (fun _=>.zero) (fun i=>if i=0 then 2 else 5) ordinaryRawVerifierFormula)

def outputSuccessful : Formula :=
  .and ((bit (dynState .search dynT dynQ) 1) 0)
    (subBound (fun _=>.zero) (fun i=>if i=0 then 2 else 3) ordinaryRawVerifierFormula)

def hardLowerRecord (d : Nat) : Formula :=
  .and ((eq dynT (clockE d dynN)) 0)
    (.and verifyingPair (.and (subBound (fun i=>.var (min i 3)) (fun i=>min i 2) (validNativeTraceFormula .search))
      (.and outputRecord (.not outputSuccessful))))

def sixNums (f : FullFormula) : FullFormula :=
  .someN (.someN (.someN (.someN (.someN (.someN f)))))

def sixStrMap (i : Nat) : Nat :=
  if i=0 then 5 else if i=1 then 0 else if i=2 then 1 else if i=3 then 2 else if i=4 then 3 else 4

/-- The legal-table failure matrix, in the old full two-sorted syntax.
The universal machine is E; existential strings are a,Y,O,F,Z, then
existential numbers m,l,T,n,b,q. Invalid-table normalization and
elimination of the displayed projection witnesses are separate lemmas. -/
def LowerExpanded (d : Nat) : FullFormula :=
  .allS (.someS (.someS (.someS (.someS (.someS
    (sixNums (.bounded (subBound (fun i=>.var (min i 5)) sixStrMap (hardLowerRecord d)))))))))

def lowerNums (M : Model) (q b n T l m : M.Num) : NEnv M :=
  fun i=>if i=0 then q else if i=1 then b else if i=2 then n else if i=3 then T else if i=4 then l else m
def lowerStrs (M : Model) (E Z F O Y a : M.Str) : SEnv M :=
  fun i=>if i=0 then E else if i=1 then Z else if i=2 then F else if i=3 then O else if i=4 then Y else a

theorem LowerExpanded_sem (M : Model) (d : Nat) (ν : NEnv M) (s : SEnv M) :
    Holds M ν s (LowerExpanded d) ↔ ∀ E : M.Str,∃ a Y O F Z : M.Str,∃ m l T n b q : M.Num,
      Eval M (lowerNums M q b n T l m) (lowerStrs M E Z F O Y a) (hardLowerRecord d) := by
  unfold LowerExpanded sixNums
  simp only [Holds,eval_subBound]
  constructor <;> intro h E
  · obtain ⟨a,Y,O,F,Z,m,l,T,n,b,q,he⟩:=h E
    refine ⟨a,Y,O,F,Z,m,l,T,n,b,q,?_⟩
    -- beyond the six used variables the environment is irrelevant;
    -- the finite source formula has a separately constant tail.
    have hs : subSEnv M (push Z (push F (push O (push Y (push a (push E s)))))) sixStrMap=lowerStrs M E Z F O Y a := by
      funext i
      by_cases hi:i<5
      · interval_cases i <;> rfl
      · have h0 : i≠0 := by omega
        have h1 : i≠1 := by omega
        have h2 : i≠2 := by omega
        have h3 : i≠3 := by omega
        have h4 : i≠4 := by omega
        simp [sixStrMap,lowerStrs,subSEnv,push,h0,h1,h2,h3,h4]
    rw [hs] at he
    have hn : subNEnv M (push q (push b (push n (push T (push l (push m ν)))))) (push Z (push F (push O (push Y (push a (push E s)))))) (fun i=>.var (min i 5))=
        lowerNums M q b n T l m := by
      funext i
      unfold lowerNums subNEnv
      by_cases h:i<5
      · interval_cases i <;> rfl
      · have hi : (5 : Nat) ≤ i := by omega
        simp only [Nat.min_eq_right hi]
        simp [ATG.TwoSorted.evalTerm,push,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega]
    rwa [hn] at he
  · obtain ⟨a,Y,O,F,Z,m,l,T,n,b,q,he⟩:=h E
    refine ⟨a,Y,O,F,Z,m,l,T,n,b,q,?_⟩
    have hs : subSEnv M (push Z (push F (push O (push Y (push a (push E s)))))) sixStrMap=lowerStrs M E Z F O Y a := by
      funext i
      by_cases hi:i<5
      · interval_cases i <;> rfl
      · have h0 : i≠0 := by omega
        have h1 : i≠1 := by omega
        have h2 : i≠2 := by omega
        have h3 : i≠3 := by omega
        have h4 : i≠4 := by omega
        simp [sixStrMap,lowerStrs,subSEnv,push,h0,h1,h2,h3,h4]
    rw [hs]
    have hn : subNEnv M (push q (push b (push n (push T (push l (push m ν)))))) (push Z (push F (push O (push Y (push a (push E s)))))) (fun i=>.var (min i 5))=
        lowerNums M q b n T l m := by
      funext i
      unfold lowerNums subNEnv
      by_cases h:i<5
      · interval_cases i <;> rfl
      · have hi : (5 : Nat) ≤ i := by omega
        simp only [Nat.min_eq_right hi]
        simp [ATG.TwoSorted.evalTerm,push,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega]
    rwa [hn]

#print axioms LowerExpanded_sem
end
end PaperI.HardNative
