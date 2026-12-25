import PaperIIIGraphFlowTable
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000

def FlowGraphValid (M : Model) (m s t : M.Num) (E : M.Str) : Prop :=
  GraphValid M m s t E false∧s≠t∧
  (∀ u,strict M u m→¬row M m u s E)∧
  (∀ u,strict M u m→¬row M m t u E)

def FlowValid (M : Model) (m s t v : M.Num) (E A O I : M.Str) : Prop :=
  M.le (M.length A) (M.mul m m)∧
  (∀ u w,strict M u m→strict M w m→ row M m u w A→ row M m u w E)∧
  CountTable M m A O false∧CountTable M m A I true∧
  M.le v m∧countBit M m s m v O∧countBit M m t m v I∧
  ∀ u a b,strict M u m→u≠s→u≠t→M.le a m→M.le b m→
    countBit M m u m a O→ countBit M m u m b I→ a=b

def CutValid (M : Model) (m s t v : M.Num) (E C X Y : M.Str) : Prop :=
  M.le (M.length C) m∧M.bit s C∧¬M.bit t C∧M.le (M.length X) (M.mul m m)∧
  (∀ u w,strict M u m→strict M w m→
    (row M m u w X↔row M m u w E∧M.bit u C∧¬M.bit w C))∧
  CountRows M (M.mul m m) X Y∧CountAt M (M.mul m m) (M.mul m m) v Y

def FlowActive (M : Model) (m u : M.Num) (A : M.Str) : Prop :=
  ∃ w,strict M w m∧row M m u w A

def FlowIn (M : Model) (m u : M.Num) (A : M.Str) : Prop :=
  ∃ w,strict M w m∧row M m w u A

def FlowSupport (M : Model) (m s t : M.Num) (E A : M.Str) : Prop :=
  (∀ u w,strict M u m→strict M w m→ row M m u w A→ row M m u w E)∧
  FlowActive M m s A∧
  ∀ u,strict M u m→u≠s→u≠t→(FlowActive M m u A↔FlowIn M m u A)

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem positive_flow_support {m s t v : M.Num} {E A O I : M.Str}
    (G:FlowGraphValid M m s t E) (H:FlowValid M m s t v E A O I) (hv:strict M M.zero v) :
    FlowSupport M m s t E A := by
  have hA := H.2.2.1
  have hI := H.2.2.2.1
  refine ⟨H.2.1,?_,?_⟩
  · exact (flow_count_positive_iff F B S hA G.1.1 H.2.2.2.2.1 H.2.2.2.2.2.1).mp hv
  · intro u hu hs ht
    obtain ⟨a,ha,hCountA⟩:=flow_count_exists F B S hA hu
    obtain ⟨b,hb,hCountB⟩:=flow_count_exists F B S hI hu
    have he:=H.2.2.2.2.2.2.2 _ _ _ hu hs ht ha hb hCountA hCountB
    have hOne:=flow_count_positive_iff F B S hA hu ha hCountA
    have hTwo:=flow_count_positive_iff F B S hI hu hb hCountB
    rw [he] at hOne
    exact hOne.symm.trans hTwo

theorem positive_cut_of_crossing {m s t v : M.Num} {E C X Y : M.Str}
    (H:CutValid M m s t v E C X Y)
    {u w : M.Num} (hu:strict M u m) (hw:strict M w m) (hE:row M m u w E)
    (hU:M.bit u C) (hW:¬M.bit w C) :
    strict M M.zero v := by
  have hX:row M m u w X:=(H.2.2.2.2.1 _ _ hu hw).mpr ⟨hE,hU,hW⟩
  have hPos:=supplied_count_positive_iff F B S H.2.2.2.2.2.1 (le_refl F _) H.2.2.2.2.2.2
  exact hPos.mpr ⟨_,rect_lt_prod F B S _ _ _ _ hu hw,hX⟩

#print axioms positive_flow_support
#print axioms positive_cut_of_crossing
end
end PaperIII.GraphCert
