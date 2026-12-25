import PaperIIIGraphMatchingUnique
import PaperIDFAModRun
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem matching_to_mod {q : Nat} (hq:0<q) {n : M.Num} {X G A : M.Str}
    (K : ∀ u v,strict M u (size M (nv M (q-1)) n)→strict M v (size M (nv M (q-1)) n)→
      (row M (size M (nv M (q-1)) n) u v G↔MatchRel M (nv M (q-1)) n X u v))
    (P:MatchValid M (target M (nv M (q-1)) n) G A) :
    ∃ Z,ModSem M q n X Z := by
  let h:=nv M (q-1)
  let m:=nv M q
  have hm:suc M h=m := by
    unfold h m
    rw [←nv_suc,show q-1+1=q by omega]
  obtain ⟨C,hC,h0,hOH,hStep⟩:=active_project_rows F B S K P
  obtain ⟨Z,hZ,hMark,hBits⟩:=mark_record F B S (area M n q) C
  have hEq : ∀ i,M.le i n→∀ a,a<q→
      (M.bit (index M i q a) Z↔row M (suc M h) i (nv M a) C) := by
    intro i hi a ha
    have hBound:=rect_inside_general F B S i n (nv M a) m hi (nv_strict F a q ha)
    change M.bit (M.add (M.mul i m) (nv M a)) Z↔M.bit (M.add (M.mul i (suc M h)) (nv M a)) C
    rw [hm,hBits _ hBound]
  refine ⟨Z,hZ,hMark,?_,?_,?_⟩
  · exact (hEq _ (F.B9 _) _ hq).mpr h0
  · intro i hi
    obtain ⟨a,ha,hA,hU⟩:=hOH i hi
    rw [hm] at ha
    obtain ⟨k,hk,he⟩:=numeral_strict_exhaust F a q ha
    subst a
    refine ⟨k,hk,?_⟩
    intro z hz
    rw [hEq _ hi _ hz]
    have hK:strict M (nv M k) (suc M h) := by rw [hm];exact nv_strict F _ _ hk
    have hZ':strict M (nv M z) (suc M h) := by rw [hm];exact nv_strict F _ _ hz
    exact (oneHot_row_iff (hOH i hi) hK hA _ hZ').trans
      ⟨fun he=>(numeral_eq F z k).mp he |>.symm,fun he=>(numeral_eq F z k).mpr he.symm⟩
  · intro i hi a ha c hc hA hC
    have ha':strict M (nv M a) (suc M h) := by rw [hm];exact nv_strict F _ _ ha
    have hc':strict M (nv M c) (suc M h) := by rw [hm];exact nv_strict F _ _ hc
    have hA':= (hEq _ hi.1 _ ha).mp hA
    have hC':= (hEq _ (suc_le_of_strict F _ _ hi) _ hc).mp hC
    have he:=hStep _ _ _ hi ha' hc' hA' hC'
    rcases he with ⟨hX,hE⟩|⟨hN,hE⟩
    · refine ⟨fun _=>?_,fun h=>False.elim (h hX)⟩
      rcases hE with ⟨he,hc0⟩|⟨hlt,he⟩
      · have e:a=q-1 := (numeral_eq F _ _).mp he
        have e0:c=0 := (numeral_eq F _ _).mp hc0
        rw [e,show q-1+1=q by omega,Nat.mod_self,e0]
      · have haL:a<q-1 := (numeral_lt F _ _).mp hlt
        have e:c=a+1 := (numeral_eq F _ _).mp he
        rw [Nat.mod_eq_of_lt (by omega),e]
    · exact ⟨fun h=>False.elim (hN h),fun _=>(numeral_eq F _ _).mp hE⟩

#print axioms matching_to_mod
end
end PaperIII.GraphCert
