import PaperIPMMComponentMass
import PaperIHardPortfolioAssembly

/-! The exact permutation product in the BIP domain agrees with the
physical hard machine's pathVertex on the same genuine transition table.
No conversion to an unrelated oracle or shifted vertex numbering. -/
namespace PaperI.PMM
open PaperI.HardNative PaperI.Native
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {N k : Nat}

def graphNext (G : Graph N k) (j v : Nat) : Nat :=
  if hj:j<k then if hv:v<N then (G ⟨j,hj⟩ ⟨v,hv⟩).val else 0 else 0

theorem graphNext_bound (G : Graph N k) (j v : Nat) (hj:j<k) (hv:v<N) : graphNext G j v<N := by
  simp only [graphNext,hj,hv,dif_pos]
  exact (G ⟨j,hj⟩ ⟨v,hv⟩).isLt

theorem native_path_eq_frame (t : Nat) (ht : 3≤t) (G : Graph (widthN t) (heightK t)) (j : Nat) (hj:j≤heightK t) :
    pathVertex (hardLayout t (graphNext G)) j=(frame G j ⟨0,Nat.pow_pos (by decide)⟩).val := by
  let Z : Fin (widthN t):=⟨0,Nat.pow_pos (by decide)⟩
  change _=(frame G j Z).val
  induction j with
  | zero=>rfl
  | succ j ih=>
    have hk:j<heightK t := by omega
    have hh:=ih hk.le
    have hw:(frame G j Z).val<widthN t := (frame G j Z).isLt
    change graphNext G j (pathVertex (hardLayout t (graphNext G)) j)=_
    rw [hh,graphNext,dif_pos hk,dif_pos hw]
    have he := frame_step G ⟨j,hk⟩
    change frame G (j+1)=(frame G j).trans (G ⟨j,hk⟩) at he
    rw [he]
    rfl

/-- For the actual distinguished hard native table, the physical
path endpoint test equals the genuine PMM predicate. -/
theorem native_endpoint_eq (t : Nat) (ht : 3≤t) (G : Graph (widthN t) (heightK t)) (v : Fin (widthN t)) :
    pathVertex (hardLayout t (graphNext G)) (heightK t)=v.val ↔
      Endpoint G ⟨0,Nat.pow_pos (by decide)⟩ v := by
  rw [native_path_eq_frame t ht G _ le_rfl]
  exact Fin.ext_iff.symm

#print axioms graphNext_bound
#print axioms native_path_eq_frame
#print axioms native_endpoint_eq
end
end PaperI.PMM
