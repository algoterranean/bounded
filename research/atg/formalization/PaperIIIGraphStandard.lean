import PaperIIIGraphCertificateSyntax
import PaperIDFAFullReversals
import Mathlib.Data.Fintype.Card

namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATGPaperIIIV0Arith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3000000

def StdWalk {m : Nat} (R : Fin m→Fin m→Prop) (s t : Fin m) (l : Nat) (f : Nat→Fin m) : Prop :=
  f 0=s∧f l=t∧∀ i < l,R (f i) (f (i+1))

def StdReach {m : Nat} (R : Fin m→Fin m→Prop) (s t : Fin m) : Prop :=
  ∃ l f,StdWalk R s t l f

theorem std_reach_refl {m : Nat} (R : Fin m→Fin m→Prop) (s : Fin m) : StdReach R s s :=
  ⟨0,fun _=>s,rfl,rfl,fun i hi=>False.elim (Nat.not_lt_zero i hi)⟩

theorem std_reach_extend {m : Nat} {R : Fin m→Fin m→Prop} {s t v : Fin m}
    (H:StdReach R s t) (he:R t v) : StdReach R s v := by
  obtain ⟨l,f,h0,hL,hStep⟩:=H
  let F:=fun i=>if i ≤ l then f i else v
  refine ⟨l+1,F,by simp [F,h0],by simp [F],?_⟩
  intro i hi
  by_cases hlt:i < l
  · have h1:i+1 ≤ l:=by omega
    simpa [F,h1,hlt.le] using hStep i hlt
  · have hei:i=l:=by omega
    subst i
    simpa [F,hL] using he

theorem std_walk_splice {m : Nat} {R : Fin m→Fin m→Prop} {s t : Fin m} {l i j : Nat}
    {f : Nat→Fin m} (H:StdWalk R s t l f) (hi:i < j) (hj:j ≤ l) (he:f i=f j) :
    ∃ F,StdWalk R s t (l-(j-i)) F := by
  let d:=j-i
  let F:=fun k : Nat=>if k ≤ i then f k else f (k+d)
  refine ⟨F,by simpa [F] using H.1,?_,?_⟩
  · by_cases h : (l - d) ≤ i
    · have hh : (l - d) = i := by unfold d at *;omega
      have hj':j=l := by unfold d at *;omega
      change (if l - d ≤ i then f (l-d) else f (l-d+d))=t
      rw [if_pos h,hh,he,hj',H.2.1]
    · have hh : (l - d) + d = l := by unfold d;omega
      change (if l - d ≤ i then f (l-d) else f (l-d+d))=t
      rw [if_neg h,hh,H.2.1]
  · intro k hk
    by_cases hki : k < i
    · have h1:k+1 ≤ i:=by omega
      have h2:k < l:=by omega
      simpa [F,hki.le,h1] using H.2.2 k h2
    · by_cases hEq:k=i
      · subst k
        have h1:¬i+1 ≤ i:=by omega
        have h2:i+1+d=j+1 := by unfold d;omega
        have h3:j < l:=by omega
        simpa [F,h1,h2,he] using H.2.2 j h3
      · have h1:¬k+1 ≤ i:=by omega
        have h2:¬k ≤ i:=by omega
        have h3:k+1+d=k+d+1:=by omega
        have h4:k+d < l:=by unfold d at *;omega
        simpa [F,h1,h2,h3] using H.2.2 (k+d) h4

theorem std_simple_walk {m : Nat} {R : Fin m→Fin m→Prop} {s t : Fin m} (H:StdReach R s t) :
    ∃ l f,l < m∧StdWalk R s t l f∧∀ i j,i ≤ l→j ≤ l→f i=f j→i=j := by
  classical
  let P:=fun l=>∃ f,StdWalk R s t l f
  have hP:∃ l,P l:=H
  let l:=Nat.find hP
  obtain ⟨f,hf⟩:=Nat.find_spec hP
  have hU:∀ i j,i ≤ l→j ≤ l→f i=f j→i=j := by
    intro i j hi hj he
    by_cases hij:i=j
    · exact hij
    · exfalso
      rcases Nat.lt_or_gt_of_ne hij with h|h
      · have hSmall:l-(j-i) < l:=by omega
        exact (Nat.find_min hP hSmall) (std_walk_splice hf h hj he)
      · have hSmall:l-(i-j) < l:=by omega
        exact (Nat.find_min hP hSmall) (std_walk_splice hf h hi he.symm)
  let g : Fin (l+1)→Fin m := fun i=>f i.val
  have hg:Function.Injective g := by
    intro i j he
    exact Fin.ext (hU _ _ (by omega) (by omega) he)
  have hc:=Fintype.card_le_of_injective g hg
  have hL:l < m:=by simpa only [Fintype.card_fin,Nat.succ_le_iff] using hc
  exact ⟨l,f,hL,hf,hU⟩

theorem standard_path_or_cut (b : Bool) : PathOrCut stdCanonical b := by
  classical
  intro m s t E hG
  change Nat at m s t
  let R : Fin m→Fin m→Prop := fun u v=>row stdCanonical m u.val v.val E
  let S : Fin m:=⟨s,Nat.lt_of_le_of_ne hG.1.1 hG.1.2⟩
  let T : Fin m:=⟨t,Nat.lt_of_le_of_ne hG.2.1.1 hG.2.1.2⟩
  by_cases hR:StdReach R S T
  · obtain ⟨l,f,hL,hF,hU⟩:=std_simple_walk hR
    obtain ⟨H,hLen,hRows⟩:=std_row_pack m l (fun i=>(f i).val) (fun i _=>(f i).isLt)
    refine Or.inl ⟨l,H,⟨hL.le,hL.ne⟩,hLen,?_,?_,?_,?_,?_⟩
    · exact (hRows _ _ (Nat.zero_le _) S.isLt).mpr (congrArg Fin.val hF.1).symm
    · exact (hRows _ _ (Nat.le_refl _) T.isLt).mpr (congrArg Fin.val hF.2.1).symm
    · intro i hi
      change Nat at i
      refine ⟨(f i).val,⟨(f i).isLt.le,(f i).isLt.ne⟩,(hRows _ _ hi (f i).isLt).mpr rfl,?_⟩
      intro r hr hR
      exact (hRows _ _ hi (Nat.lt_of_le_of_ne hr.1 hr.2)).mp hR
    · intro i j r hi hj hr hI hJ
      change Nat at i j r
      have hI':r=(f i).val := (hRows _ _ hi (Nat.lt_of_le_of_ne hr.1 hr.2)).mp hI
      have hJ':r=(f j).val := (hRows _ _ hj (Nat.lt_of_le_of_ne hr.1 hr.2)).mp hJ
      exact hU _ _ hi hj (Fin.ext (hI'.symm.trans hJ'))
    · intro i u v hi hu hv hU' hV'
      change Nat at i u v
      have hi':i < l:=Nat.lt_of_le_of_ne hi.1 hi.2
      have hE1:u=(f i).val := (hRows i u hi'.le (Nat.lt_of_le_of_ne hu.1 hu.2)).mp hU'
      have hE2:v=(f (i+1)).val := (hRows (i+1) v (Nat.succ_le_of_lt hi') (Nat.lt_of_le_of_ne hv.1 hv.2)).mp hV'
      rw [hE1,hE2]
      exact hF.2.2 i hi'
  · let raw:List Bool := (List.range m).map (fun i=>if hi:i < m then decide (StdReach R S ⟨i,hi⟩) else false)
    let C : stdCanonical.Str := ⟨trim raw,trim_canon raw⟩
    have hBit (i : Nat) (hi:i < m) :
        stdCanonical.bit i C↔StdReach R S ⟨i,hi⟩ := by
      change rawBit i (trim raw)↔_
      rw [trim_bit]
      unfold rawBit raw
      simp [List.getElem?_map,List.getElem?_range hi,hi]
    refine Or.inr ⟨C,?_,?_,?_,?_⟩
    · change (trim raw).length ≤ m
      exact (trim_length raw).trans (by simp [raw])
    · exact (hBit s S.isLt).mpr (std_reach_refl R S)
    · exact fun h=>hR ((hBit t T.isLt).mp h)
    · intro u v hu hv huB he
      change Nat at u v
      have hu':u < m:=Nat.lt_of_le_of_ne hu.1 hu.2
      have hv':v < m:=Nat.lt_of_le_of_ne hv.1 hv.2
      exact (hBit v hv').mpr (std_reach_extend ((hBit u hu').mp huB) he)

theorem standard_path_or_cut_literal (b : Bool) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s (pathOrCutFormula b) := (path_or_cut_sem _ _ _ _).mpr (standard_path_or_cut b)

#print axioms std_reach_refl
#print axioms std_reach_extend
#print axioms std_walk_splice
#print axioms std_simple_walk
#print axioms standard_path_or_cut
#print axioms standard_path_or_cut_literal
end
end PaperIII.GraphCert
