import PaperIIIGraphHallSyntax
import PaperIDFAFullReversals
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sort
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATGPaperIIIV0Arith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

theorem std_pack_rows (m k : Nat) (f : Fin k→Fin m) :
    ∃ U : stdCanonical.Str,stdCanonical.le (stdCanonical.length U) (k*m)∧
      ∀ (i : Fin k) (u : Fin m),row stdCanonical m i.val u.val U↔u=f i := by
  by_cases hk:k=0
  · subst k
    exact ⟨⟨[],Or.inl rfl⟩,by change 0≤0*m; simp,fun i=>Fin.elim0 i⟩
  · let a:=fun i : Nat=>if hi:i < k then (f ⟨i,hi⟩).val else 0
    obtain ⟨U,hL,hRows⟩:=std_row_pack m (k-1) a (fun i hi=>by
      have hi':i<k:=by omega
      simp only [a,dif_pos hi']
      exact (f ⟨i,hi'⟩).isLt)
    have he:k-1+1=k:=by omega
    rw [he] at hL
    refine ⟨U,hL,?_⟩
    intro i u
    rw [hRows _ _ (by omega) u.isLt]
    simp [a,i.isLt,Fin.ext_iff]

theorem std_ordered_set {m : Nat} (T : Finset (Fin m)) :
    ∃ U : stdCanonical.Str,Ordered stdCanonical m T.card U∧
      ∀ u : Fin m, Member stdCanonical m T.card u.val U↔u∈T := by
  let f:=T.orderEmbOfFin rfl
  obtain ⟨U,hL,hRows⟩:=std_pack_rows m T.card f
  refine ⟨U,⟨hL,?_,?_⟩,?_⟩
  · intro i hi
    let I:Fin T.card:=⟨i,Nat.lt_of_le_of_ne hi.1 hi.2⟩
    refine ⟨(f I).val,⟨(f I).isLt.le,(f I).isLt.ne⟩,(hRows I (f I)).mpr rfl,?_⟩
    intro v hv hV
    exact congrArg Fin.val ((hRows I ⟨v,Nat.lt_of_le_of_ne hv.1 hv.2⟩).mp hV)
  · intro i j u v hi hj hij hu hv hI hJ
    let I:Fin T.card:=⟨i,Nat.lt_of_le_of_ne hi.1 hi.2⟩
    let J:Fin T.card:=⟨j,Nat.lt_of_le_of_ne hj.1 hj.2⟩
    have hI':u=(f I).val:=congrArg Fin.val ((hRows I ⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩).mp hI)
    have hJ':v=(f J).val:=congrArg Fin.val ((hRows J ⟨v,Nat.lt_of_le_of_ne hv.1 hv.2⟩).mp hJ)
    rw [hI',hJ']
    have hlt:(f I).val < (f J).val:=f.strictMono (show I<J from Nat.lt_of_le_of_ne hij.1 hij.2)
    exact ⟨hlt.le,hlt.ne⟩
  · intro u
    constructor
    · rintro ⟨i,hi,hI⟩
      let I:Fin T.card:=⟨i,Nat.lt_of_le_of_ne hi.1 hi.2⟩
      rw [(hRows I u).mp hI]
      exact T.orderEmbOfFin_mem rfl I
    · intro hu
      let I:Fin T.card:=(T.orderIsoOfFin rfl).symm ⟨u,hu⟩
      have he:f I=u:=by
        change T.orderEmbOfFin rfl I=u
        rw [←Finset.coe_orderIsoOfFin_apply]
        simp [I]
      exact ⟨I.val,⟨I.isLt.le,I.isLt.ne⟩,(hRows I u).mpr he.symm⟩

theorem standard_hall_model (t : Nat) (E : stdCanonical.Str) (H:HallCondition stdCanonical t E) :
    ∃ A,MatchValid stdCanonical t E A := by
  classical
  let m:=t+1
  let N : Fin t→Finset (Fin m) := fun u=>Finset.univ.filter (fun v=>v.val≠0∧row stdCanonical m u.val v.val E)
  have hh:∀ U : Finset (Fin t), U.card≤(U.biUnion N).card := by
    intro U
    let emb : Fin t ↪ Fin m:=⟨fun u=>⟨u.val,by omega⟩,fun i j h=>Fin.ext (congrArg (fun z:Fin m=>z.val) h)⟩
    let S:=U.map emb
    let T:=U.biUnion N
    obtain ⟨V,hV,hMem⟩:=std_ordered_set S
    obtain ⟨W,hW,hMemW⟩:=std_ordered_set T
    have hsize:S.card=U.card:=Finset.card_map _
    rw [←hsize]
    apply H S.card T.card V W hV hW
    · intro u hu hU
      let u':Fin m:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
      obtain ⟨a,ha,he⟩:=Finset.mem_map.mp ((hMem u').mp hU)
      have he':a.val=u:=congrArg Fin.val he
      have hlt:a.val<t:=a.isLt
      rw [he'] at hlt
      exact ⟨hlt.le,hlt.ne⟩
    · intro v hv hV'
      let v':Fin m:=⟨v,Nat.lt_of_le_of_ne hv.1 hv.2⟩
      obtain ⟨u,hu,hN⟩:=Finset.mem_biUnion.mp ((hMemW v').mp hV')
      exact (Finset.mem_filter.mp hN).2.1
    · intro u v hu hv hvT hU hE
      let u':Fin t:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
      let v':Fin m:=⟨v,Nat.lt_succ_of_le hvT⟩
      have hmemS:emb u'∈S:=(hMem (emb u')).mp hU
      obtain ⟨a,ha,he⟩:=Finset.mem_map.mp hmemS
      have he':a=u':=emb.injective he
      subst a
      apply (hMemW v').mpr
      exact Finset.mem_biUnion.mpr ⟨u',ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hv.2,hE⟩⟩
  obtain ⟨f,hf,hEdge⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hh
  obtain ⟨A,hL,hRows⟩:=std_pack_rows m t f
  refine ⟨A,⟨?_,?_,?_,?_,?_⟩⟩
  · exact Nat.le_trans hL (Nat.mul_le_mul_right m (Nat.le_succ _))
  · intro u hu
    let I:Fin t:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
    have hE:=(Finset.mem_filter.mp (hEdge I)).2
    exact ⟨(f I).val,⟨Nat.zero_le _,Ne.symm hE.1⟩,Nat.le_of_lt_succ (f I).isLt,(hRows I (f I)).mpr rfl⟩
  · intro u v hu hv hA
    let I:Fin t:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
    let V:Fin m:=⟨v,Nat.lt_succ_of_le hv⟩
    have he:V=f I:=(hRows I V).mp hA
    have hR := (Finset.mem_filter.mp (hEdge I)).2
    rw [←he] at hR
    exact hR
  · intro u v w hu hv hw hV hW
    let I:Fin t:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
    let V:Fin m:=⟨v,Nat.lt_succ_of_le hv⟩
    let W:Fin m:=⟨w,Nat.lt_succ_of_le hw⟩
    exact congrArg Fin.val (((hRows I V).mp hV).trans ((hRows I W).mp hW).symm)
  · intro u w v hu hw hv hU hW
    let I:Fin t:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
    let J:Fin t:=⟨w,Nat.lt_of_le_of_ne hw.1 hw.2⟩
    let V:Fin m:=⟨v,Nat.lt_succ_of_le hv⟩
    exact congrArg Fin.val (hf (((hRows I V).mp hU).symm.trans ((hRows J V).mp hW)))

theorem standard_hall_literal (b : Bool) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s (hallFormula b) :=
  (hall_formula_sem _ _ _ _).mpr (fun t E _ H=>standard_hall_model t E H)

#print axioms std_pack_rows
#print axioms std_ordered_set
#print axioms standard_hall_model
#print axioms standard_hall_literal
end
end PaperIII.GraphCert
