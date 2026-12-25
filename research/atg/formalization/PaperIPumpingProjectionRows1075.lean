import PaperIPumpingFullGrammar1074

/-! Exact final field bits and completeness of the physical G_J row
schedule, all in arbitrary models of bare V0. -/
namespace ATG.PaperIPumpingProjectionRows1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingPrefix1074 ATG.PaperIPumpingRuleRows1074 ATG.PaperIPumpingFields1074
open ATG.PaperIPumpingRaw1074 ATG.PaperIPumpingRawExact1074 ATG.PaperIPumpingRecord1074
open ATG.PaperIPumpingTables1073 ATG.PaperIPumpingModelParse1073
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent

variable {M : Model} (A : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include A HV ss

theorem term_cover (J a : M.Num) (hJ : M.le M.one J)
    (H : termRule M a M.zero) :
    ∃ r,strict M r (rows M J) ∧ Data M J r a M.zero M.zero := by
  have hsum : M.le M.one (M.add J J) := le_trans A HV ss _ _ _ hJ (A.B8 _ _)
  rcases H.1 with rfl|rfl
  · exact ⟨M.zero,(A.B11 _ _).mp (A.B9 _),Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  · exact ⟨M.one,(A.B11 _ _).mp hsum,Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)⟩

theorem bin_cover (J a b c : M.Num) (hJ : M.le M.one J)
    (H : binRule M J a b c) :
    ∃ r,strict M r (rows M J) ∧ Data M J r a b M.one ∧ b=c := by
  obtain ⟨he,hb,hbJ,ha⟩ := H
  have hbpos : strict M M.zero b := ⟨A.B9 _,Ne.symm hb⟩
  rcases ha with rfl|⟨ha,haj⟩
  · have hu : M.le (suc M J) (M.add J J) := add_le_add_left A HV ss _ _ J hJ
    have hr := le_trans A HV ss _ _ _ (suc_le_suc A _ _ hbJ) hu
    exact ⟨suc M b,(A.B11 _ _).mp hr,Or.inr (Or.inr (Or.inl ⟨rfl,hbpos,hbJ,rfl,rfl⟩)),he⟩
  · have hbJ' : strict M b J := strict_le_trans A HV ss _ _ _ ((A.B11 _ _).mp (le_refl A _)) (ha ▸ haj)
    have hr : M.le (M.add J (suc M b)) (M.add J J) := add_le_add_left A HV ss _ _ J (ha ▸ haj)
    exact ⟨M.add J (suc M b),(A.B11 _ _).mp hr,Or.inr (Or.inr (Or.inr ⟨rfl,hbpos,hbJ',ha,rfl⟩)),he⟩

theorem final_field_exact (D : M.Str) (J q w z r a b g f v x : M.Num)
    (hpow : Rel M cnExp ss w z) (HD : FieldSem M ss D J q w z)
    (hr : strict M r (rows M J)) (hd : Data M J r a b g)
    (hf : M.le f (twoM M)) (hF : fieldValue M f a b v) (hx : M.le x q) :
    M.bit (idxM M (offsetM M q w r f) w x) D ↔ x=v := by
  rw [HD r a b g f v w x hr hd hf hF (le_refl A _) hx]
  constructor
  · intro hp
    exact pref_unique A HV ss w z v w x v hp (pref_end A HV ss w z v hpow)
  · intro he; subst x; exact pref_end A HV ss w z v hpow

theorem proj_row (D G : M.Str) (J q w z r a b g : M.Num)
    (hJ : M.le M.one J) (hpow : Rel M cnExp ss w z)
    (HD : FieldSem M ss D J q w z) (HG : RawSem M D G J q w)
    (hr : strict M r (rows M J)) (hd : Data M J r a b g) :
    (M.bit (startM M q w r) G↔g=M.one) ∧ ¬M.bit (endM M q w r) G ∧
    (∀ x,M.le x q→(M.bit (idxM M (offsetM M q w r M.zero) w x) D↔ x=a)) ∧
    (∀ x,M.le x q→(M.bit (idxM M (offsetM M q w r M.one) w x) D↔ x=b)) ∧
    (∀ x,M.le x q→(M.bit (idxM M (offsetM M q w r (twoM M)) w x) D↔ x=b)) := by
  refine ⟨raw_tag A HV ss D G J q w r a b g hJ HG hr hd,
    raw_end_false A HV ss D G J q w r HG hr,?_,?_,?_⟩
  · intro x hx
    exact final_field_exact A HV ss D J q w z r a b g M.zero a x hpow HD hr hd (A.B9 _) (Or.inl ⟨rfl,rfl⟩) hx
  · intro x hx
    exact final_field_exact A HV ss D J q w z r a b g M.one b x hpow HD hr hd (A.B8 _ _) (Or.inr (Or.inl ⟨rfl,rfl⟩)) hx
  · intro x hx
    exact final_field_exact A HV ss D J q w z r a b g (twoM M) b x hpow HD hr hd (le_refl A _) (Or.inr (Or.inr ⟨rfl,rfl⟩)) hx

#print axioms term_cover
#print axioms bin_cover
#print axioms final_field_exact
#print axioms proj_row
end ATG.PaperIPumpingProjectionRows1075
