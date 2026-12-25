import PaperIHardJointConcrete
import PaperIVirtualWordSyntax
import PaperIIIV0Mod

/-! Literal projection elimination in arbitrary V0 models. The only
physical quantified strings of the lower body are E,Y,Z; all three
views F,a,O use actual bounded addresses and explicit marks. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.VirtualWordSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def lowerPhysical (M : Model) (E Z Y : M.Str) : SEnv M :=
  fun i=>if i=0 then E else if i=1 then Z else Y

def projectionAddress (which d : Nat) (i : NTerm) : NTerm :=
  if which=2 then .add (.add (.var (d+2)) .one) i
  else if which=3 then dynOutBit .search dynT (fun _=>i) d
  else .add (.add (.add (.var (d+2)) .one) (.var (d+2))) i

def projectionLen (which d : Nat) : NTerm :=
  .var (d+(if which=2 then 2 else if which=3 then 4 else 5))

def projectionBit (which d : Nat) (i : NTerm) : Formula :=
  .or (.eq i (projectionLen which d))
    (.and (.and (.le i (projectionLen which d)) (.not (.eq i (projectionLen which d))))
      (.bit (projectionAddress which d i) (if which=3 then 1 else 2)))

def lowerView : Words where
  length d j:=if j=0 then .length 0 else if j=1 then .length 1 else if j=4 then .length 2
    else .add (projectionLen j d) .one
  bit d j i:=if j=0 then .bit i 0 else if j=1 then .bit i 1 else if j=4 then .bit i 2
    else projectionBit j d i
  equal _ _ _:=.falsum

def lowerProjectedBody (d : Nat) : Formula := virtFormula lowerView 0 (hardLowerRecord d)

theorem hardLowerRecord_noeq (d : Nat) : noStringEquality (hardLowerRecord d) := by
  unfold hardLowerRecord
  change True ∧ _
  repeat' constructor

theorem projectionLen_push (which d : Nat) (M : Model) (ν : NEnv M) (s : SEnv M) (x : M.Num) :
    evalTerm M (push x ν) s (projectionLen which (d+1))=evalTerm M ν s (projectionLen which d) := by
  unfold projectionLen
  by_cases h:which=2 <;> by_cases h':which=3 <;> simp [h,h',evalTerm,push,Nat.add_assoc]

theorem projectionAddress_eval (M : Model) (which d : Nat) (ν : NEnv M) (s : SEnv M) (i : NTerm) :
    evalTerm M ν s (projectionAddress which d i)=
    if which=2 then M.add (M.add (ν (d+2)) M.one) (evalTerm M ν s i)
    else if which=3 then M.add
      (M.add (M.mul (M.add (ν d) (evalTerm M ν s (numeral 2 d))) (ν (d+1)))
        (M.mul (ν (d+3)) (evalTerm M ν s (dynRowSize .search d))))
      (M.add (evalTerm M ν s (dynOutBase .search d)) (M.add (M.add (ν (d+3)) M.one) (evalTerm M ν s i)))
    else M.add (M.add (M.add (ν (d+2)) M.one) (ν (d+2))) (evalTerm M ν s i) := by
  by_cases h2:which=2
  · simp [projectionAddress,h2,evalTerm]
  · by_cases h3:which=3
    · simp [projectionAddress,h2,h3,dynOutBit,dynBase,dynRankSize,dynQ,dynB,dynT,add,mul,succ,free,numeral,NativeFormula.one,NativeFormula.zero,evalTerm]
    · simp [projectionAddress,h2,h3,evalTerm]

/-- A marked projection is built from the given physical word(s) by one
bounded comprehension, including the marker and all higher implicit zeros. -/
theorem acquire_projection (M : Model) (HV : Satisfies M V0.Axiom)
    (ν : NEnv M) (s : SEnv M) (which : Nat) :
    ∃ A : M.Str, M.length A=M.add (evalTerm M ν s (projectionLen which 0)) M.one ∧
      ∀ x : M.Num, M.bit x A↔
        (x=evalTerm M ν s (projectionLen which 0) ∨
          strict M x (evalTerm M ν s (projectionLen which 0)) ∧
          M.bit (evalTerm M (push x ν) s (projectionAddress which 1 (.var 0))) (s (if which=3 then 1 else 2))) := by
  let B:=basic_facts M HV s
  let m:=evalTerm M ν s (projectionLen which 0)
  obtain ⟨A,hA,hbit⟩:=comprehension_of_satisfies M HV (projectionBit which 1 (.var 0)) ν s (M.add m M.one)
  have hm : strict M m (suc M m) := (B.B11 _ _).mp (le_refl B _)
  have eqn (x : M.Num) : Eval M (push x ν) s (projectionBit which 1 (.var 0))↔
      (x=m∨strict M x m∧M.bit (evalTerm M (push x ν) s (projectionAddress which 1 (.var 0))) (s (if which=3 then 1 else 2))) := by
    unfold projectionBit
    simp only [Eval,evalTerm]
    rw [projectionLen_push]
    rfl
  have hb : M.bit m A := (hbit m hm).mpr ((eqn m).mpr (Or.inl rfl))
  have hlen := length_marker B _ A hA hb
  refine ⟨A,hlen,?_⟩
  intro x
  by_cases hx:strict M x (suc M m)
  · exact (hbit x hx).trans (eqn x)
  · constructor
    · intro h;exact (hx (hlen ▸ B.L1 _ _ h)).elim
    · rintro (rfl|⟨hh,_⟩)
      · exact (hx hm).elim
      · exact (hx (strict_le_trans B HV s _ _ _ hh hm.1)).elim

#print axioms hardLowerRecord_noeq
#print axioms projectionLen_push
#print axioms projectionAddress_eval
#print axioms acquire_projection
end
end PaperI.HardNative
