import ClockRect3494
namespace G3494
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.PrefixInternal PaperI.PrefixAcquire
set_option maxHeartbeats 4000000

-- Comprehension formula on physical bit k, parameters t,d,D;
-- rows through d copied; later rows saturated at t.
def padBit : Formula :=
  .or (.eq (.var 0) (.mul (.add (.var 3) .one) (.add (.var 1) .one)))
    (.someLE (.var 3) (.someLE (.var 2)
      (.and (.eq (.var 2) (.add (.mul (.var 1) (.add (.var 3) .one)) (.var 0)))
        (.or (.and (.le (.var 1) (.var 4)) (.bit (.var 2) 0))
          (.and (.not (.le (.var 1) (.var 4))) (.eq (.var 0) (.var 3)))))))

def padEnv (M:Model)(t d D:M.Num):NEnv M:=fun i=>if i=0 then t else if i=1 then d else D

def PadPred (M:Model)(t d D k:M.Num)(W:M.Str):Prop:=
  k=carea M t D ∨ ∃i,M.le i D∧∃j,M.le j t∧k=caddr M t i j∧
    ((M.le i d∧M.bit k W)∨(¬M.le i d∧j=t))

theorem padBit_exact (M:Model)(t d D k:M.Num)(W:M.Str):
    Eval M (push k (padEnv M t d D)) (fun _=>W) padBit ↔ PadPred M t d D k W:=by
  rfl

theorem physical_pad (M:Model)(HV:Satisfies M V0.Axiom)(t d D:M.Num)(W:M.Str):
    ∃Z:M.Str,M.length Z=suc M (carea M t D)∧M.bit (carea M t D) Z∧
      ∀i,M.le i D→∀j,M.le j t→
        (CBit M t Z i j↔(M.le i d∧CBit M t W i j)∨(¬M.le i d∧j=t)):=by
  let ss:SEnv M:=fun _=>W
  let F:=basic_facts M HV ss
  let B:=suc M (carea M t D)
  let L:NTerm:=.add (.mul (.add (.var 2) .one) (.add (.var 0) .one)) .one
  obtain ⟨Z,hZ,hbits⟩:=(V0.comp_semantics M padBit L (padEnv M t d D) ss).mp
    (HV _ (V0.Axiom.compOf L padBit) (padEnv M t d D) ss)
  change M.le (M.length Z) B at hZ
  have hspec (k:M.Num)(hk:strict M k B):M.bit k Z↔PadPred M t d D k W:=
    (hbits k hk).trans (padBit_exact M t d D k W)
  have hm:strict M (carea M t D) B:=(F.B11 _ _).mp (le_refl F _)
  have hb: M.bit (carea M t D) Z := (hspec _ hm).mpr (Or.inl rfl)
  refine ⟨Z,F.B7 _ _ hZ (suc_le_of_strict F _ _ (F.L1 _ _ hb)),hb,?_⟩
  intro i hi j hj
  have hlt:strict M (caddr M t i j) (carea M t D):=
    rect_inside_general F HV ss i D j (suc M t) hi ((F.B11 _ _).mp hj)
  have hs:=hspec (caddr M t i j) (strict_le_trans F HV ss _ _ _ hlt (le_suc F _ _ (le_refl F _)))
  change M.bit (caddr M t i j) Z↔_
  rw [hs]
  constructor
  · rintro (he|⟨i',hi',j',hj',he,hp⟩)
    · exact False.elim (hlt.2 he)
    · obtain ⟨hiE,hjE⟩:=rect_unique_general F HV ss i i' j j' (suc M t)
        ((F.B11 _ _).mp hj) ((F.B11 _ _).mp hj') he
      subst i';subst j';exact hp
  · intro h;exact Or.inr ⟨i,hi,j,hj,rfl,h⟩

theorem clock_extend (M:Model)(HV:Satisfies M V0.Axiom)(b t d D:M.Num)(W:M.Str)
    (hb:M.le M.one b)(hd:M.le d D)(h:ClockRect M b t d W):
    ∃Z:M.Str,ClockRect M b t D Z:=by
  let ss:SEnv M:=fun _=>W
  let F:=basic_facts M HV ss
  obtain ⟨Z,hZ,hmarker,hbit⟩:=physical_pad M HV t d D W
  obtain ⟨_,_,ht,hstart,hend,hrows,hstep⟩:=h
  have hs (i j:M.Num)(hi:M.le i D)(hj:M.le j t)(hid:M.le i d):
      CBit M t Z i j↔CBit M t W i j:=by rw [hbit i hi j hj];simp [hid]
  have hl (i j:M.Num)(hi:M.le i D)(hj:M.le j t)(hid:¬M.le i d):
      CBit M t Z i j↔j=t:=by rw [hbit i hi j hj];simp [hid]
  have hlast:M.le t (M.mul b t):=by
    have h:=mul_mono_left F HV ss M.one b t hb
    simpa [mul_oneI F HV ss t,mul_comm F HV ss t b] using h
  refine ⟨Z,hZ,hmarker,ht,?_,?_,?_,?_⟩
  · exact (hs _ _ (F.B9 _) ht (F.B9 _)).mpr hstart
  · by_cases hD:M.le D d
    · have he:=F.B7 _ _ hD hd
      exact (hs _ _ (le_refl F _) (le_refl F _) hD).mpr (he.symm ▸ hend)
    · exact (hl _ _ (le_refl F _) (le_refl F _) hD).mpr rfl
  · intro i hi
    by_cases he:M.le i d
    · obtain ⟨v,hv,hj⟩:=hrows i he
      exact ⟨v,hv,fun j hj' => (hs i j hi hj' he).trans (hj j hj')⟩
    · exact ⟨t,le_refl F _,fun j hj=>hl i j hi hj he⟩
  · intro i hi hlt u hu v hv hbu hbv
    have hi1:M.le (suc M i) D:=suc_le_of_strict F _ _ hlt
    by_cases hid:M.le (suc M i) d
    · have hi' :strict M i d:=strict_le_trans F HV ss _ _ _ ((F.B11 i i).mp (le_refl F i)) hid
      exact hstep i hi'.1 hi' u hu v hv ((hs _ _ hi hu hi'.1).mp hbu) ((hs _ _ hi1 hv hid).mp hbv)
    · have heV:v=t:=(hl _ _ hi1 hv hid).mp hbv
      by_cases hiold:M.le i d
      · have heI:i=d:=by
          by_contra hn;exact hid (suc_le_of_strict F _ _ ⟨hiold,hn⟩)
        obtain ⟨a,ha,hrow⟩:=hrows i hiold
        have heU:u=a:=(hrow u hu).mp ((hs _ _ hi hu hiold).mp hbu)
        have heT:t=a:=(hrow t (le_refl F _)).mp (heI.symm ▸ hend)
        rw [heU.trans heT.symm,heV]
        exact Or.inr ⟨hlast,rfl⟩
      · have heU:u=t:=(hl _ _ hi hu hiold).mp hbu
        rw [heU,heV];exact Or.inr ⟨hlast,rfl⟩

#print axioms padBit_exact
#print axioms physical_pad
#print axioms clock_extend
end G3494
