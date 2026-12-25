import PaperIIIGraphKonigFinite
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATGPaperIIIV0Arith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem std_rect_pack (m k : Nat) (R : Fin k→Fin m→Prop) :
    ∃ U : stdCanonical.Str,stdCanonical.le (stdCanonical.length U) (k*m)∧
      ∀ (i : Fin k) (u : Fin m),row stdCanonical m i.val u.val U↔R i u := by
  classical
  let raw:List Bool := (List.range (k*m)).map (fun j=>if hi:j/m<k then
    if hu:j%m<m then decide (R ⟨j/m,hi⟩ ⟨j%m,hu⟩) else false else false)
  let U:stdCanonical.Str:=⟨trim raw,trim_canon raw⟩
  refine ⟨U,?_,?_⟩
  · change (trim raw).length≤k*m
    exact (trim_length raw).trans (by simp [raw])
  · intro i u
    have hm:0<m:=Nat.zero_lt_of_lt u.isLt
    have hBound:i.val*m+u.val<k*m:=by
      have hmul:=Nat.mul_le_mul_right m (show i.val+1≤k by omega)
      rw [Nat.add_mul,Nat.one_mul] at hmul
      omega
    have hDiv:(i.val*m+u.val)/m=i.val:=by rw [Nat.mul_comm i.val m,Nat.mul_add_div hm,Nat.div_eq_of_lt u.isLt,Nat.add_zero]
    have hMod:(i.val*m+u.val)%m=u.val:=by rw [Nat.mul_comm i.val m,Nat.mul_add_mod,Nat.mod_eq_of_lt u.isLt]
    change rawBit (i.val*m+u.val) (trim raw)↔_
    rw [trim_bit]
    unfold rawBit raw
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hBound,hDiv,hMod,i.isLt,u.isLt]

theorem standard_konig_model (t : Nat) (E : stdCanonical.Str) :
    ∃ k U A C,PartialMatching stdCanonical t k E U A∧Cover stdCanonical t k E C := by
  classical
  let m:=t+1
  let N : Fin t→Finset (Fin m):=fun u=>Finset.univ.filter (fun v=>v.val≠0∧row stdCanonical m u.val v.val E)
  obtain ⟨S,D,f,hS,hCard,hF,hInject⟩:=finite_deficiency (m:=m) (by omega) N
  let T:=S.biUnion N
  let emb : Fin t ↪ Fin m:=⟨fun u=>⟨u.val,by omega⟩,fun i j h=>Fin.ext (congrArg (fun z:Fin m=>z.val) h)⟩
  let UL:=D.map emb
  obtain ⟨U,hU,hMember⟩:=std_ordered_set UL
  have hUL:UL.card=D.card:=Finset.card_map _
  rw [hUL] at hU hMember
  obtain ⟨A,hLA,hRows⟩:=std_rect_pack m t (fun i u=>i∈D∧u=f i)
  have hMem (u : Fin t):Member stdCanonical m D.card u.val U↔u∈D:=by
    change Member stdCanonical m D.card (emb u).val U↔u∈D
    rw [hMember (emb u)]
    constructor
    · intro H
      obtain ⟨i,hi,he⟩:=Finset.mem_map.mp H
      exact (emb.injective he) ▸ hi
    · intro H;exact Finset.mem_map.mpr ⟨u,H,rfl⟩
  have hP:PartialMatching stdCanonical t D.card E U A := by
    refine ⟨hU,?_,?_,?_,?_,?_,?_⟩
    · intro u hu hB
      let V:Fin m:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
      obtain ⟨i,hi,he⟩:=Finset.mem_map.mp ((hMember V).mp hB)
      have hEq:i.val=u:=congrArg Fin.val he
      have hLT:i.val<t:=i.isLt
      rw [hEq] at hLT
      exact ⟨hLT.le,hLT.ne⟩
    · exact Nat.le_trans hLA (Nat.mul_le_mul_right m (Nat.le_succ _))
    · intro u hu hB
      let I:Fin t:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
      have hD: I∈D:=(hMem I).mp hB
      have hE:=(Finset.mem_filter.mp (hF I hD)).2
      exact ⟨(f I).val,⟨Nat.zero_le _,Ne.symm hE.1⟩,Nat.le_of_lt_succ (f I).isLt,
        (hRows I (f I)).mpr ⟨hD,rfl⟩⟩
    · intro u v hu hv hA
      let I:Fin t:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
      let V:Fin m:=⟨v,Nat.lt_succ_of_le hv⟩
      obtain ⟨hD,hEq⟩:=(hRows I V).mp hA
      have hE:=(Finset.mem_filter.mp (hF I hD)).2
      rw [←hEq] at hE
      exact ⟨(hMem I).mpr hD,hE⟩
    · intro u v w hu hv hw hV hW
      let I:Fin t:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
      let V:Fin m:=⟨v,Nat.lt_succ_of_le hv⟩
      let W:Fin m:=⟨w,Nat.lt_succ_of_le hw⟩
      exact congrArg Fin.val (((hRows I V).mp hV).2.trans ((hRows I W).mp hW).2.symm)
    · intro u w v hu hw hv hU' hW
      let I:Fin t:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
      let J:Fin t:=⟨w,Nat.lt_of_le_of_ne hw.1 hw.2⟩
      let V:Fin m:=⟨v,Nat.lt_succ_of_le hv⟩
      obtain ⟨hI,hFI⟩:=(hRows I V).mp hU'
      obtain ⟨hJ,hFJ⟩:=(hRows J V).mp hW
      exact congrArg Fin.val (hInject I hI J hJ (hFI.symm.trans hFJ))
  let w:=m*2
  let L : Fin t ↪ Fin w:=⟨fun i=>⟨i.val*2,by omega⟩,fun i j he=>Fin.ext (by
    have h:=congrArg (fun z:Fin w=>z.val) he;change i.val*2=j.val*2 at h;omega)⟩
  let R : Fin m ↪ Fin w:=⟨fun i=>⟨i.val*2+1,by omega⟩,fun i j he=>Fin.ext (by
    have h:=congrArg (fun z:Fin w=>z.val) he;change i.val*2+1=j.val*2+1 at h;omega)⟩
  let Cset:=(Sᶜ.map L)∪(T.map R)
  have hDis:Disjoint (Sᶜ.map L) (T.map R):=by
    rw [Finset.disjoint_left]
    intro z hL hR
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hL
    obtain ⟨j,_,he⟩:=Finset.mem_map.mp hR
    have h:=congrArg (fun z:Fin w=>z.val) he
    change j.val*2+1=i.val*2 at h
    omega
  have hCcard:Cset.card=D.card:=by
    unfold Cset
    rw [Finset.card_union_of_disjoint hDis,Finset.card_map,Finset.card_map,Finset.card_compl,Fintype.card_fin,hCard]
  obtain ⟨C,hC,hMemC⟩:=std_ordered_set Cset
  rw [hCcard] at hC hMemC
  refine ⟨D.card,U,A,C,hP,?_,?_⟩
  · exact hC
  · intro u v hu hv hvT hE
    let I:Fin t:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
    let V:Fin m:=⟨v,Nat.lt_succ_of_le hvT⟩
    by_cases hSu:I∈S
    · apply Or.inr
      have hN:V∈N I:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hv.2,hE⟩
      have hT:V∈T:=Finset.mem_biUnion.mpr ⟨I,hSu,hN⟩
      have hMem: R V∈Cset:=Finset.mem_union_right _ (Finset.mem_map.mpr ⟨V,hT,rfl⟩)
      simpa [coverWidth,rightTag,target,vertex,nv,ATGPaperIIIModEntail.numValue,suc,stdCanonical,w,m,R] using (hMemC (R V)).mpr hMem
    · apply Or.inl
      have hMem:L I∈Cset:=Finset.mem_union_left _ (Finset.mem_map.mpr ⟨I,Finset.mem_compl.mpr hSu,rfl⟩)
      simpa [coverWidth,leftTag,target,vertex,nv,ATGPaperIIIModEntail.numValue,suc,stdCanonical,w,m,L] using (hMemC (L I)).mpr hMem

theorem standard_konig_literal (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s konigFormula :=
  (konig_formula_sem _ _ _).mpr (fun t E _=>standard_konig_model t E)

#print axioms std_rect_pack
#print axioms standard_konig_model
#print axioms standard_konig_literal
end
end PaperIII.GraphCert
