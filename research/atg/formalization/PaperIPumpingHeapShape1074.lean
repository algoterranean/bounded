import PaperIPumpingHeapValueBounds1074
import PaperIPumpingHeapTable1074

namespace ATG.PaperIPumpingHeapCoords1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperIPumpingHeapSelector1074 ATG.PaperIPumpingModelParse1073
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATGPaperIIIPureBitLength ATGPaperIIICNBare ATGPaperIIICNExponent
set_option maxHeartbeats 1500000
noncomputable section
variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include F HV ss

theorem field_index_bound (j n r : M.Num) (C : Coord M ss j n (suc M r))
    (k : Nat) (v : M.Num) (hf : FieldValue M ss j n r (nv M k) v C) : k≤6 := by
  have h1:=nv_one F HV ss
  unfold FieldValue at hf
  rcases hf with h|h|h|h|h|h|h
  · by_contra hn;exact nv_ne F k 0 (by omega) h.1
  · by_contra hn;exact nv_ne F k 1 (by omega) (h.1.trans h1.symm)
  · by_contra hn;exact nv_ne F k 2 (by omega) h.1
  · by_contra hn;exact nv_ne F k 3 (by omega) h.1
  · by_contra hn;exact nv_ne F k 4 (by omega) h.1
  · by_contra hn;exact nv_ne F k 5 (by omega) h.1
  · by_contra hn;exact nv_ne F k 6 (by omega) h.1

theorem heap_data (j J n : M.Num) (hn : Rel M cnExp ss j n) (hj : strict M j J) :
    ∃ N : M.Num,∃ P : M.Str,suc M N=dbl M n ∧ strict M M.zero n ∧
      Shape M (suc M J) n N P ∧
      (pbit M P M.zero 0 M.zero ∧ pbit M P M.zero 1 M.zero ∧
        pbit M P M.zero 2 n ∧ pbit M P M.zero 3 M.zero) ∧
      ∀ r,strict M r N→∀ C:Coord M ss j n (suc M r),∀ k:Nat,∀ v,
        FieldValue M ss j n r (nv M k) v C →
        M.le v (capM M (suc M J) n N) ∧ pbit M P r k v := by
  classical
  have hnp:=cn_positive F HV ss j n hn
  have hd : strict M M.zero (dbl M n):=strict_le_trans F HV ss _ _ _ hnp (F.B8 _ _)
  obtain ⟨N,_,hN⟩:=F.B12 (dbl M n) (Ne.symm hd.2)
  let q:=suc M J
  have hNpos : strict M M.zero N := by
    refine ⟨F.B9 _,?_⟩
    intro he
    have h1n:=one_le_positive F HV ss n hnp
    have hdle:=dbl_mono F HV ss M.one n h1n
    have hOne : suc M M.zero=M.one := zero_add F HV ss _
    rw [←hN,←he,hOne,dbl] at hdle
    exact not_suc_le_self F M.one hdle
  obtain ⟨P,hP⟩:=heapTable_create M HV ss j n N q
  have get (r:M.Num) (hr:strict M r N) (C:Coord M ss j n (suc M r)) (k:Nat) (v:M.Num)
      (hf:FieldValue M ss j n r (nv M k) v C) :
      M.le v (capM M q n N) ∧ pbit M P r k v := by
    have hk:=field_index_bound F HV ss j n r C k v hf
    obtain ⟨p,hp⟩:=parent_exists F HV ss r
    have hev: v=value M C p k :=(field_value_exact F HV ss j n r C p hp k hk v).mp hf
    have hb : M.le v (cap M q n N) := by rw [hev];exact value_bound F HV ss j J n N r p C hj hN hr hp k hk
    refine ⟨hb,?_⟩
    exact (hP r (nv M k) v).mpr ⟨hr,nv_le F _ _ hk,hb,
      ⟨C,coord_small F HV ss j J n N r C hj,hf⟩⟩
  have hcoord (r:M.Num) (hr:strict M r N) : Nonempty (Coord M ss j n (suc M r)) := by
    have hr' := suc_strict_mono F HV ss _ _ hr
    rw [hN] at hr'
    exact coord_exists F HV ss j n _ hn ⟨F.B9 _,Ne.symm (F.B1 _)⟩ hr'
  have shape : Shape M q n N P := by
    refine ⟨?_,?_⟩
    · intro r hr k hk
      obtain ⟨t,ht,rfl⟩:=numeral_exhaust F k 6 hk
      obtain ⟨C⟩:=hcoord r hr
      obtain ⟨p,hp⟩:=parent_exists F HV ss r
      let v:=value M C p t
      have hv:=value_bound F HV ss j J n N r p C hj hN hr hp t ht
      refine ⟨v,hv,fun x hx=>?_⟩
      constructor
      · intro hbit
        have hsem:=(hP r (nv M t) x).mp hbit
        exact (field_sem_exact F HV ss j J n N r C hj p hp t ht x).mp hsem.2.2.2
      · intro he
        subst x
        exact (get r hr C t v ((field_value_exact F HV ss j n r C p hp t ht v).mpr rfl)).2
    · intro r hr
      obtain ⟨C⟩:=hcoord r hr
      obtain ⟨p,hp⟩:=parent_exists F HV ss r
      by_cases hb:C.b=M.one
      · apply Or.inl
        exact (get r hr C 6 M.zero ((field_value_exact F HV ss j n r C p hp 6 (by decide) _).mpr
          (by simp [value,branch,hb]))).2
      · apply Or.inr
        exact (get r hr C 6 M.one ((field_value_exact F HV ss j n r C p hp 6 (by decide) _).mpr
          (by simp [value,branch,hb]))).2
  let Z : Coord M ss j n (suc M M.zero):=
    ⟨M.zero,j,M.one,n,M.zero,cn_zero M ss,hn,zero_add F HV ss j,ATGPaperIIIBitGuardModel.one_mul F HV ss n,
      by unfold suc;rw [F.B3,zero_add F HV ss],one_positive F HV ss⟩
  have hp : Par M M.zero M.zero:=Or.inl ⟨rfl,rfl⟩
  have h0:=get M.zero hNpos Z 0 M.zero ((field_value_exact F HV ss j n _ Z _ hp 0 (by decide) _).mpr
    (by simp [value,label]))
  have h1:=get M.zero hNpos Z 1 M.zero ((field_value_exact F HV ss j n _ Z _ hp 1 (by decide) _).mpr
    (by simp [value,start,Z,zero_mul F HV ss]))
  have h2:=get M.zero hNpos Z 2 n ((field_value_exact F HV ss j n _ Z _ hp 2 (by decide) _).mpr
    (by simp [value,finish,Z,suc,zero_add F HV ss,ATGPaperIIIBitGuardModel.one_mul F HV ss]))
  have h3:=get M.zero hNpos Z 3 M.zero ((field_value_exact F HV ss j n _ Z _ hp 3 (by decide) _).mpr rfl)
  exact ⟨N,P,hN,hnp,shape,⟨h0.2,h1.2,h2.2,h3.2⟩,get⟩

#print axioms field_index_bound
#print axioms heap_data
end
end ATG.PaperIPumpingHeapCoords1074
