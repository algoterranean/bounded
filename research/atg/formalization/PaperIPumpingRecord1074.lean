import PaperIPumpingRawExact1074

namespace ATG.PaperIPumpingRecord1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GrammarPackedFields ATG.GrammarWholeFormula ATG.GrammarBounded
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingPrefix1074 ATG.PaperIPumpingRuleRows1074 ATG.PaperIPumpingModelParse1073
open ATG.PaperIPumpingFields1074 ATG.PaperIPumpingRaw1074 ATG.PaperIPumpingRawExact1074
open ATG.GuardedResourcePrograms ATGPaperIIIPureBitLength ATGPaperIIICNExponent

def Packed (M : Model) (q w o v : M.Num) (G D : M.Str) : Prop :=
  M.le (M.add o w) (M.length G) ∧ M.le v q ∧
  M.bit (idxM M o M.zero M.zero) D ∧ M.bit (idxM M o w v) D ∧
  (∀ t,M.le t w→∃ x,M.le x q∧∀ y,M.le y q→(M.bit (idxM M o t y) D↔y=x)) ∧
  (∀ t,strict M t w→∀ x,M.le x q→∀ y,M.le y q→
    M.bit (idxM M o t x) D→M.bit (idxM M o (suc M t) y) D→
      ((M.bit (M.add o t) G∧y=suc M (M.add x x))∨(¬M.bit (M.add o t) G∧y=M.add x x)))

theorem packed_eval (M : Model) (ns : NEnv M) (ss : SEnv M) :
    Eval M ns ss packedMatrix ↔ Packed M (ns 0) (ns 1) (ns 2) (ns 3) (ss 1) (ss 0) := by
  simp only [packedMatrix,Packed,Eval,V0.lt,V0.iffB,indexTerm,pairT_model,evalTerm,push,idxM,suc,strict]
  constructor
  · rintro ⟨hl,hv,h0,he,hr,hs⟩
    refine ⟨hl,hv,h0,he,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,h⟩ := hr t ht
      exact ⟨x,hx,fun y hy=>⟨(h y hy).1,(h y hy).2⟩⟩
    · intro t ht x hx y hy h1 h2
      exact hs t ht.1 ht x hx y hy ⟨h1,h2⟩
  · rintro ⟨hl,hv,h0,he,hr,hs⟩
    refine ⟨hl,hv,h0,he,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,h⟩ := hr t ht
      exact ⟨x,hx,fun y hy=>⟨(h y hy).1,(h y hy).2⟩⟩
    · intro t ht ht' x hx y hy h
      exact hs t ht' x hx y hy h.1 h.2

theorem fieldAt_eval (M : Model) (ns : NEnv M) (ss : SEnv M) (q w o v : NTerm) :
    Eval M ns ss (fieldAt q w o v) ↔ Packed M (evalTerm M ns ss q) (evalTerm M ns ss w)
      (evalTerm M ns ss o) (evalTerm M ns ss v) (ss 1) (ss 0) := by
  rw [fieldAt,eval_subBound,packed_eval]
  rfl

def FieldSem (M : Model) (ss : SEnv M) (D : M.Str) (J q w z : M.Num) : Prop :=
  ∀ r a b g f v t x,
    strict M r (rows M J)→Data M J r a b g→M.le f (twoM M)→fieldValue M f a b v→M.le t w→M.le x q→
    (M.bit (idxM M (offsetM M q w r f) t x) D ↔ Pref M ss w z v t x)

variable {M : Model} (A : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include A HV ss

theorem packed_construct (D G : M.Str) (J q w z r a b g f v : M.Num)
    (hJ : M.le M.one J) (hq : q=suc M J) (hpow : Rel M cnExp ss w z)
    (hz : strict M q z) (hG : M.length G=suc M (startM M q w (rows M J)))
    (HD : FieldSem M ss D J q w z) (HG : RawSem M D G J q w)
    (hr : strict M r (rows M J)) (hd : Data M J r a b g)
    (hf : M.le f (twoM M)) (hF : fieldValue M f a b v) :
    Packed M q w (offsetM M q w r f) v G D := by
  let o:=offsetM M q w r f
  have hdata := data_bounds A HV ss J r a b g hJ hd
  have hJq : M.le J q := hq.symm ▸ le_suc A _ _ (le_refl A _)
  have hv : M.le v q := by
    rcases hF with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact le_trans A HV ss _ _ _ hdata.1 hJq
    · exact le_trans A HV ss _ _ _ hdata.2.1 hJq
    · exact le_trans A HV ss _ _ _ hdata.2.1 hJq
  have hvz := le_strict_trans A HV ss _ _ _ hv hz
  have hField (t x : M.Num) (ht : M.le t w) (hx : M.le x q) :
      M.bit (idxM M o t x) D↔Pref M ss w z v t x := HD r a b g f v t x hr hd hf hF ht hx
  have hle : M.le (M.add o w) (M.length G) := by
    rw [hG]
    change M.le (M.add (offsetM M q w r f) w) _
    rw [offset_plus A HV ss]
    exact le_suc A _ _ (rawPos_before A HV ss q w r (rows M J) _ hr
      (slot_inside A HV ss w f w hf (le_refl A _))).1
  refine ⟨hle,hv,(hField _ _ (A.B9 _) (A.B9 _)).mpr (pref_start A HV ss w z v hpow hvz),
    (hField _ _ (le_refl A _) hv).mpr (pref_end A HV ss w z v hpow),?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,hPref⟩ := pref_total A HV ss w z v t hpow ht
    have hxq := le_trans A HV ss _ _ _ hx hv
    refine ⟨x,hxq,fun y hy=>?_⟩
    constructor
    · intro hb
      exact pref_unique A HV ss w z v t y x ((hField t y ht hy).mp hb) hPref
    · intro he; subst y; exact (hField t x ht hxq).mpr hPref
  · intro t ht x hx y hy hX hY
    have ht' := suc_le_of_strict A _ _ ht
    have hPX := (hField t x ht.1 hx).mp hX
    have hPY := (hField (suc M t) y ht' hy).mp hY
    rcases pref_step A HV ss w z v t x y hPX hPY with he|he
    · refine Or.inr ⟨?_,he⟩
      intro hbit
      obtain ⟨x',hx',y',hy',hX',hY',hE⟩ :=
        (raw_field A HV ss D G J q w r f t HG hr hf ht).mp hbit
      have hEqX := pref_unique A HV ss w z v t x' x ((hField t x' ht.1 hx').mp hX') hPX
      have hEqY := pref_unique A HV ss w z v (suc M t) y' y ((hField _ _ ht' hy').mp hY') hPY
      rw [hEqX,hEqY,he] at hE
      exact ((A.B11 _ _).mp (le_refl A _)).2 hE
    · exact Or.inl ⟨(raw_field A HV ss D G J q w r f t HG hr hf ht).mpr ⟨x,hx,y,hy,hX,hY,he⟩,he⟩

#print axioms packed_eval
#print axioms fieldAt_eval
#print axioms packed_construct
end ATG.PaperIPumpingRecord1074
