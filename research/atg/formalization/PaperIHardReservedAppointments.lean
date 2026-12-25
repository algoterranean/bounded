import GuardedAdviceHull
import PaperIReservedFairGeneric

/-! Genuine finite appointment schedule on a seed with a fixed finite
pfx of numeric generator metadata. Schedule labels depend only on the
enumerated finite program support; no low-depth selector for a boundary
is assumed. All metadata and appointed numbers are within the original
finite advice bound, so uniform finite omission survives. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII
open PaperI.Native PaperI.NativeFormula PaperI.TerminalAmbient PaperI.AppointmentFair
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceAppointment
open ATG.CoordinateResourcePrograms (getS)
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 1000000

/-- Original concrete code enumeration and real bounded native YES test.
The pfx is a fixed finite metadata list. Its entries are not chosen
from the future appointments. -/
def hardEvalWith {X : Type} (p : Nat) (H : Nat→Nat) (host : X→Nat)
    (input : X→Bits) (metadata : X→List Nat) (j : Nat) (x : X) (a : List Nat) :=
  getS (runA p H (host x) (input x)
    (combineAdvice (metadata x) (fun k=>a.getD k 0)) (codeAt j))

theorem hardEvalWith_full {X : Type} (p : Nat) (H : Nat→Nat) (host : X→Nat)
    (input : X→Bits) (metadata : X→List Nat) (j : Nat) (x : X) (a : List Nat) :
    hardEvalWith p H host input metadata j x (a.take (support (codeAt j)))=
      hardEvalWith p H host input metadata j x a := by
  unfold hardEvalWith
  rw [finite_support _ _ _ _ _ _ (codeAt j) (fun i hi=>combineAdvice_take _ _ _ _ hi)]

def hardAdviceSeed {X : Type} (p : Nat) (H : Nat→Nat) (host : X→Nat) (input : X→Bits)
    (metadata : X→List Nat) (x : Nat→X) (ts : Nat→List Nat) : AdviceSeed :=
  ⟨p,fun i=>host (x i),H,fun i=>input (x i),
    fun i=>combineAdvice (metadata (x i)) (fun k=>(ts i).getD k 0)⟩

/-- Finite uniform avoidance of the actual program family yields the
same generator sequence with both all omissions and all genuine terminal
appointments. Caller specifies the concrete standard CNF appointment
family C, not an assumed efficient transition selector. -/
theorem fair_reserved_seed {X : Type} (p : Nat) (H : Nat→Nat)
    (budget T host : X→Nat) (input : X→Bits) (metadata : X→List Nat) (C : X→Nat→Bits)
    (Avoid : X→Bits→Prop)
    (hmeta : ∀ x j,(metadata x).getD j 0≤T x)
    (hf : ∀ k,∃ x,k≤budget x ∧ ∀ a : Nat→Nat,(∀ j,a j≤T x)→∀ j<k,
      Avoid x (getS (runA p H (host x) (input x) a (codeAt j)))) :
    ∃ x : Nat→X,∃ ts : Nat→List Nat,
      (∀ i,i≤budget (x i)) ∧ (∀ i,(ts i).length=i) ∧
      (∀ i j,(ts i).getD j 0≤T (x i)) ∧
      (∀ A : AProgram,∀ᶠ i in (U : Filter Nat),
        Avoid (x i) (sr (hardAdviceSeed p H host input metadata x ts) A i)) ∧
      (∀ A : AProgram,∀ᶠ i in (U : Filter Nat),
        PaperI.TerminalAmbient.Selected listModel (fun j=>Yes listModel
          (sr (hardAdviceSeed p H host input metadata x ts) A i) (C (x i) j)) (T (x i))
          ((ts i).getD (slot (fun j=>support (codeAt j)) (Encodable.encode A)) 0)) := by
  let Av (j : Nat) (x : X) (a : Nat→Nat) :=
    Avoid x (getS (runA p H (host x) (input x) (combineAdvice (metadata x) a) (codeAt j)))
  have hf' : ∀ k,∃ x,k≤budget x∧∀ a : Nat→Nat,(∀ j,a j≤T x)→∀ j<k,Av j x a := by
    intro k
    obtain ⟨x,hx,hh⟩:=hf k
    exact ⟨x,hx,fun a ha j hj=>hh _ (combineAdvice_bounded _ _ _ (hmeta x) ha) j hj⟩
  obtain ⟨x,ts,hx,hl,hb,ha,hs⟩:=fair_simultaneous_seed budget T
    (fun j=>support (codeAt j)) (hardEvalWith p H host input metadata) [] C Av hf'
  refine ⟨x,ts,hx,hl,hb,?_,?_⟩
  · intro A
    apply (ha (Encodable.encode A)).mono
    intro i hi
    unfold Av at hi
    rw [codeAt_complete] at hi
    exact hi
  · intro A
    apply (hs (Encodable.encode A)).mono
    intro i hi
    rw [hardEvalWith_full,show hardEvalWith p H host input metadata (Encodable.encode A) (x i) (ts i)=
      sr (hardAdviceSeed p H host input metadata x ts) A i by
        unfold hardEvalWith sr execute hardAdviceSeed
        rw [codeAt_complete]] at hi
    exact hi

/-- The actual appointment entry is a named numeric constant at the
offset after the fixed metadata. -/
theorem reserved_named_appointment {X : Type} (p : Nat) (H : Nat→Nat)
    (host : X→Nat) (input : X→Bits) (metadata : X→List Nat) (r : Nat)
    (x : Nat→X) (ts : Nat→List Nat) (hm : ∀ i,(metadata (x i)).length=r) (j i : Nat) :
    nr (hardAdviceSeed p H host input metadata x ts) (.advice (r+j)) i=(ts i).getD j 0 := by
  change combineAdvice (metadata (x i)) (fun k=>(ts i).getD k 0) (r+j)=_
  unfold combineAdvice
  rw [hm,if_neg (by omega : ¬r+j<r),Nat.add_sub_cancel_left]

theorem reserved_named_metadata {X : Type} (p : Nat) (H : Nat→Nat)
    (host : X→Nat) (input : X→Bits) (metadata : X→List Nat) (r : Nat)
    (x : Nat→X) (ts : Nat→List Nat) (hm : ∀ i,(metadata (x i)).length=r) {j : Nat} (hj:j<r) (i : Nat) :
    nr (hardAdviceSeed p H host input metadata x ts) (.advice j) i=(metadata (x i)).getD j 0 := by
  change combineAdvice (metadata (x i)) (fun k=>(ts i).getD k 0) j=_
  unfold combineAdvice
  rw [hm,if_pos hj]

#print axioms hardEvalWith_full
#print axioms fair_reserved_seed
#print axioms reserved_named_appointment
#print axioms reserved_named_metadata
end
end PaperI.HardNative
