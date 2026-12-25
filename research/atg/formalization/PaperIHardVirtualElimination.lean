import PaperIHardVirtualProjection

namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.VirtualWordSyntax
open ATGPaperIIIV0Arith
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def depthAgrees (M : Model) (ν : NEnv M) (d : Nat) (μ : NEnv M) : Prop :=
  ∀ j, μ (d+j)=ν j

theorem depthAgrees_push (M : Model) (ν : NEnv M) (d : Nat) (μ : NEnv M) (h:depthAgrees M ν d μ) (x : M.Num) :
    depthAgrees M ν (d+1) (push x μ) := by
  intro j
  have he:d+1+j=(d+j)+1 := by omega
  rw [he]
  exact h j

theorem projectionLen_depth (M : Model) (ν μ : NEnv M) (s : SEnv M) (d which : Nat)
    (h : depthAgrees M ν d μ) :
    evalTerm M μ s (projectionLen which d)=evalTerm M ν s (projectionLen which 0) := by
  unfold projectionLen
  simp only [evalTerm,Nat.zero_add]
  exact h _

theorem projectionAddress_depth (M : Model) (ν μ : NEnv M) (s : SEnv M) (d which : Nat)
    (h : depthAgrees M ν d μ) (i : NTerm) :
    evalTerm M μ s (projectionAddress which d i)=
      evalTerm M (push (evalTerm M μ s i) ν) s (projectionAddress which 1 (.var 0)) := by
  have h0 : μ d=ν 0 := by simpa using h 0
  have h1:=h 1; have h2':=h 2; have h3':=h 3
  by_cases h2:which=2
  · simp [projectionAddress,h2,evalTerm,push,h2',show (1+2:Nat)=3 by decide]
  · by_cases h3:which=3
    · simp [projectionAddress,h2,h3,dynOutBit,dynBase,dynRankSize,dynRowSize,dynOutBase,dynCellBase,
        dynHeadBase,dynQ,dynB,dynN,dynT,dynK,tapes,add,mul,succ,free,numeral,NativeFormula.one,NativeFormula.zero,
        evalTerm,push,h0,h1,h2',h3',natTerm]
    · simp [projectionAddress,h2,h3,evalTerm,push,h2']

def projectionSpec (M : Model) (ν : NEnv M) (s : SEnv M) (which : Nat) (A : M.Str) : Prop :=
  M.length A=M.add (evalTerm M ν s (projectionLen which 0)) M.one ∧
  ∀ x : M.Num,M.bit x A↔(x=evalTerm M ν s (projectionLen which 0)∨
    strict M x (evalTerm M ν s (projectionLen which 0))∧
    M.bit (evalTerm M (push x ν) s (projectionAddress which 1 (.var 0))) (s (if which=3 then 1 else 2)))

theorem projectionSpec_tail (M : Model) (ν : NEnv M) (s : SEnv M) (j : Nat) (A : M.Str)
    (h2:j≠2) (h3:j≠3) (h : projectionSpec M ν s 5 A) : projectionSpec M ν s j A := by
  simpa [projectionSpec,projectionAddress,projectionLen,h2,h3] using h

theorem projection_bit_depth (M : Model) (ν μ : NEnv M) (s : SEnv M) (d j : Nat) (A : M.Str)
    (h : depthAgrees M ν d μ) (hA:projectionSpec M ν s j A) (i : NTerm) :
    Eval M μ s (projectionBit j d i)↔M.bit (evalTerm M μ s i) A := by
  unfold projectionBit
  simp only [Eval]
  rw [projectionLen_depth M ν μ s d j h,projectionAddress_depth M ν μ s d j h]
  exact (hA.2 _).symm

theorem lowerProjected_eval (M : Model) (d : Nat) (ν : NEnv M) (E Z Y F O a : M.Str)
    (hf : projectionSpec M ν (lowerPhysical M E Z Y) 2 F)
    (ho : projectionSpec M ν (lowerPhysical M E Z Y) 3 O)
    (ha : projectionSpec M ν (lowerPhysical M E Z Y) 5 a) :
    Eval M ν (lowerPhysical M E Z Y) (lowerProjectedBody d) ↔
      Eval M ν (lowerStrs M E Z F O Y a) (hardLowerRecord d) := by
  let s:=lowerPhysical M E Z Y
  let v:=lowerStrs M E Z F O Y a
  unfold lowerProjectedBody
  apply virtual_eval_noeq M lowerView s v (depthAgrees M ν)
    (depthAgrees_push M ν) _ _ _ (hardLowerRecord_noeq d) 0 ν (fun j=>by simp)
  · intro k μ j h
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j;rfl
      · by_cases h4:j=4
        · subst j;rfl
        · have hs : projectionSpec M ν s j (v j) := by
            by_cases h2:j=2
            · subst j;exact hf
            · by_cases h3:j=3
              · subst j;exact ho
              · simpa [v,lowerStrs,h0,h1,h2,h3,h4] using projectionSpec_tail M ν s j a h2 h3 ha
          simp only [lowerView,h0,h1,h4,if_false,evalTerm]
          rw [projectionLen_depth M ν μ s k j h,hs.1]
  · intro k μ j i h
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j;rfl
      · by_cases h4:j=4
        · subst j;rfl
        · have hs : projectionSpec M ν s j (v j) := by
            by_cases h2:j=2
            · subst j;exact hf
            · by_cases h3:j=3
              · subst j;exact ho
              · simpa [v,lowerStrs,h0,h1,h2,h3,h4] using projectionSpec_tail M ν s j a h2 h3 ha
          simp only [lowerView,h0,h1,h4,if_false]
          exact projection_bit_depth M ν μ s k j (v j) h hs i

theorem lowerProjected_expand (M : Model) (HV : Satisfies M V0.Axiom)
    (d : Nat) (ν : NEnv M) (E Z Y : M.Str)
    (h : Eval M ν (lowerPhysical M E Z Y) (lowerProjectedBody d)) :
    ∃ F O a : M.Str,Eval M ν (lowerStrs M E Z F O Y a) (hardLowerRecord d) := by
  obtain ⟨F,hF⟩:=acquire_projection M HV ν (lowerPhysical M E Z Y) 2
  obtain ⟨O,hO⟩:=acquire_projection M HV ν (lowerPhysical M E Z Y) 3
  obtain ⟨a,ha⟩:=acquire_projection M HV ν (lowerPhysical M E Z Y) 5
  exact ⟨F,O,a,(lowerProjected_eval M d ν E Z Y F O a hF hO ha).mp h⟩

#print axioms depthAgrees_push
#print axioms projectionLen_depth
#print axioms projectionAddress_depth
#print axioms projectionSpec_tail
#print axioms projection_bit_depth
#print axioms lowerProjected_eval
#print axioms lowerProjected_expand
end
end PaperI.HardNative
