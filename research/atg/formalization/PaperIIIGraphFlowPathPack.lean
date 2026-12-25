import PaperIIIGraphFlowResidual
import PaperIIIGraphStandard
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATGPaperIIIV0Arith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 2500000

theorem standard_simple_path_pack (m l : Nat) (s t : Fin m) (E : stdCanonical.Str)
    (f : Nat→Fin m) (hL:l<m)
    (hF:StdWalk (fun u v=>row stdCanonical m u.val v.val E) s t l f)
    (hU:∀ i j,i≤l→j≤l→f i=f j→i=j) :
    ∃ H,SimplePath stdCanonical m s.val t.val l E H := by
  obtain ⟨H,hLen,hRows⟩:=std_row_pack m l (fun i=>(f i).val) (fun i _=>(f i).isLt)
  refine ⟨H,⟨⟨hL.le,hL.ne⟩,hLen,?_,?_,?_,?_,?_⟩⟩
  · exact (hRows _ _ (Nat.zero_le _) s.isLt).mpr (congrArg Fin.val hF.1).symm
  · exact (hRows _ _ (Nat.le_refl _) t.isLt).mpr (congrArg Fin.val hF.2.1).symm
  · intro i hi
    change Nat at i
    exact ⟨(f i).val,⟨(f i).isLt.le,(f i).isLt.ne⟩,(hRows _ _ hi (f i).isLt).mpr rfl,
      fun r hr hR=>(hRows _ _ hi (Nat.lt_of_le_of_ne hr.1 hr.2)).mp hR⟩
  · intro i j r hi hj hr hI hJ
    change Nat at i j r
    have hI':r=(f i).val := (hRows _ _ hi (Nat.lt_of_le_of_ne hr.1 hr.2)).mp hI
    have hJ':r=(f j).val := (hRows _ _ hj (Nat.lt_of_le_of_ne hr.1 hr.2)).mp hJ
    exact hU _ _ hi hj (Fin.ext (hI'.symm.trans hJ'))
  · intro i u v hi hu hv hU' hV'
    change Nat at i u v
    have hi':i<l:=Nat.lt_of_le_of_ne hi.1 hi.2
    have hE1:u=(f i).val := (hRows i u hi'.le (Nat.lt_of_le_of_ne hu.1 hu.2)).mp hU'
    have hE2:v=(f (i+1)).val := (hRows (i+1) v (Nat.succ_le_of_lt hi') (Nat.lt_of_le_of_ne hv.1 hv.2)).mp hV'
    rw [hE1,hE2]
    exact hF.2.2 i hi'

#print axioms standard_simple_path_pack
end
end PaperIII.GraphCert
