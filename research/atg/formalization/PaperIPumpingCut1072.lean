import PaperIPumpingLiteral1072

namespace ATG.PaperIPumpingCut1072
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingPower1072
open ATG.GrammarClosed ATG.GrammarTreeBundle ATG.GrammarBundleCut
open ATG.PowerGrammarHorizon ATG.CanonicalStrings ATG.NonstandardStrings ATG.MonotoneTV0
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws

theorem P2num_model (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (n : M.Num) :
    Eval M (fun _=>n) s P2num ↔ Pow2M M n := by
  let F := basic_facts M HV s
  simp only [P2num,V0.lt,Eval,evalTerm,push,Pow2M,strict]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,?_⟩
    intro d hd hdiv
    rcases two_divides_or_odd F HV s d with he|⟨q,hq⟩
    · exact he
    · exfalso
      have hqq : M.le q d := le_trans F HV s _ _ _
        (mul_le_of_pos_left F HV s (nv M 2) q (two_positive F)) (hq.symm ▸ F.B8 _ _)
      have hh : M.add (M.add q q) M.one=d := by rw [← two_mul F HV s,hq]
      exact hdiv.1.2 ((h d hd ⟨⟨q,hqq,hh⟩,hdiv.2⟩).symm)
  · rintro ⟨hn,h⟩
    refine ⟨hn,?_⟩
    intro d hd hD
    by_contra hne
    obtain ⟨q,hq,he⟩ := hD.1
    have hpos : strict M M.zero d := by
      refine ⟨F.B9 _,?_⟩
      intro hz
      have h0 := hD.2
      obtain ⟨t,ht,het⟩ := h0
      rw [← hz,mul_comm F HV s,F.B5] at het
      exact hn.2 het
    have H := h d hd ⟨⟨one_le_positive F HV s d hpos,Ne.symm hne⟩,hD.2⟩
    apply (odd_not_even F HV s d q ?_) H
    rw [two_mul F HV s,he]

theorem P2raw_model (M : Model) (HV : Satisfies M V0.Axiom) (n : M.Num) (F : M.Str) :
    Eval M (fun _=>n) (fun _=>F) P2Raw ↔
      Marked M n F ∧ Pow2M M n ∧ ∀ i,strict M i n→¬M.bit i F := by
  simp only [P2Raw,Eval,evalTerm,push,Marked]
  rw [P2num_model M HV (fun _=>F) n]
  constructor
  · rintro ⟨hl,hb,hp,h⟩
    exact ⟨⟨hl,hb⟩,hp,fun i hi=>h i hi.1 hi.2⟩
  · rintro ⟨⟨hl,hb⟩,hp,h⟩
    exact ⟨hl,hb,hp,fun i hi hn=>h i ⟨hi,hn⟩⟩

theorem marked_zero (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (n : M.Num) :
    ∃ X : M.Str,Marked M n X ∧ ∀ i,strict M i n→¬M.bit i X := by
  let F := basic_facts M HV s
  obtain ⟨X,hX,h⟩ := comprehension_of_satisfies M HV (.eq (.var 0) (.var 1))
    (fun _=>n) s (suc M n)
  have hb : M.bit n X := (h n ((F.B11 _ _).mp (le_refl F _))).mpr rfl
  have hl := suc_le_of_strict F _ _ (F.L1 n X hb)
  refine ⟨X,⟨F.B7 _ _ hX hl,hb⟩,?_⟩
  intro i hi hib
  have he := (h i ((F.B11 _ _).mp hi.1)).mp hib
  exact hi.2 he

theorem repeat2_length (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (n p u v x y z m : M.Num) (F F' : M.Str)
    (hf : Factor M n p u v x y z) (hr : Repeat M m (M.add M.one M.one) u v x y z F F') :
    m=M.add n (M.add v y) ∧ strict M M.zero (M.add v y) ∧ M.le (M.add v y) p := by
  let A := basic_facts M HV s
  obtain ⟨hn,hd,hp⟩ := hf
  have he := hr.1
  unfold RepLength at he
  have htwo : M.add M.one M.one=nv M 2 := by rw [nv_two A HV s]; rfl
  rw [htwo,two_mul A HV s,two_mul A HV s] at he
  refine ⟨?_,hd,?_⟩
  · rw [he,← hn]
    letI : Std.Associative M.add := ⟨add_assoc A HV s⟩
    letI : Std.Commutative M.add := ⟨add_comm A HV s⟩
    ac_rfl
  · have h := add_le_add_right A HV s v (M.add v x) y (A.B8 _ _)
    exact le_trans A HV s _ _ _ h hp

noncomputable section
theorem cut_no_once (ns : NEnv canonicalCut) (ss : SEnv canonicalCut) :
    ¬ Holds canonicalCut ns ss Once := by
  intro H
  have h := (Pump_semantics canonicalCut ns ss false).mp H
  let M := canonicalCut
  have HV : Satisfies M V0.Axiom := canonicalCut_satisfies_V0
  obtain ⟨p,hp,h⟩ := h qCut wCut mCut eCut zCut dCut ATG.GrammarCut.literalGrammar
    wCertCut tCut bCut cut_valid
  obtain ⟨j,n,hn,hpn,_⟩ := next_power M HV ss p hp
  obtain ⟨F,hm,hzero⟩ := marked_zero M HV ss n
  have hP2 := (P2raw_model M HV n F).mpr ⟨hm,cn_image_pow2 (basic_facts M HV ss) HV ss j n hn,hzero⟩
  obtain ⟨P,hP⟩ := (cut_tree_equivalent n F hm).mp hP2
  obtain ⟨u,v,x,y,z,hf,hr⟩ := h n F P ⟨hpn.1,hm,hP⟩
  obtain ⟨m,F',P',hm',hrep,hparse⟩ := hr (M.add M.one M.one) (Or.inr rfl)
  obtain ⟨he,hd,hdp⟩ := repeat2_length M HV ss n p u v x y z m F F' hf hrep
  have hP2' := (cut_tree_equivalent m F' hm').mpr ⟨P',hparse⟩
  have hp' := ((P2raw_model M HV m F').mp hP2').2.1
  exact pumped_between_impossible M HV ss j n p (M.add v y) hn hpn hd hdp (he ▸ hp')

theorem Once_nonproof_TV0 : ¬ Provable TV0Axiom Once :=
  countermodel_nonproof canonicalCut cut_satisfies_TV0 (fun _=>eCut)
    (fun _=>emptyMarked) (cut_no_once _ _)

theorem Full_nonproof_TV0 : ¬ Provable TV0Axiom Full :=
  countermodel_nonproof canonicalCut cut_satisfies_TV0 (fun _=>eCut)
    (fun _=>emptyMarked) (fun h=>cut_no_once _ _ (full_implies_once _ _ _ h))

end
#print axioms P2num_model
#print axioms P2raw_model
#print axioms marked_zero
#print axioms repeat2_length
#print axioms cut_no_once
#print axioms Once_nonproof_TV0
#print axioms Full_nonproof_TV0
end ATG.PaperIPumpingCut1072
