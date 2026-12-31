import ClockPrefix3502
namespace G3502
open G3494 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.ActualDecisionSyntax PaperI.PrefixInternal PaperI.PrefixAcquire
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 4000000

-- Same actual bounded grid comprehension as G3494, now arbitrary
-- next row r, not an assumed saturated row.
def appendBit : Formula :=
  .or (.eq (.var 0) (.mul (.add (.var 3) .one) (.add (.var 1) .one)))
    (.someLE (.var 3) (.someLE (.var 2)
      (.and (.eq (.var 2) (.add (.mul (.var 1) (.add (.var 3) .one)) (.var 0)))
        (.or (.and (.le (.var 1) (.var 4)) (.bit (.var 2) 0))
          (.and (.not (.le (.var 1) (.var 4))) (.eq (.var 0) (.var 6)))))))

def appendEnv (M:Model)(t d D r:M.Num):NEnv M:=fun i=>if i=0 then t else if i=1 then d else if i=2 then D else r

def AppendPred (M:Model)(t d D r k:M.Num)(W:M.Str):Prop:=
  k=carea M t D ∨ ∃i,M.le i D∧∃j,M.le j t∧k=caddr M t i j∧
    ((M.le i d∧M.bit k W)∨(¬M.le i d∧j=r))

theorem appendBit_exact (M:Model)(t d D r k:M.Num)(W:M.Str):
    Eval M (push k (appendEnv M t d D r)) (fun _=>W) appendBit ↔ AppendPred M t d D r k W:=by
  rfl

theorem physical_append (M:Model)(HV:Satisfies M V0.Axiom)(t d D r:M.Num)(W:M.Str):
    ∃Z:M.Str,M.length Z=suc M (carea M t D)∧M.bit (carea M t D) Z∧
      ∀i,M.le i D→∀j,M.le j t→
        (CBit M t Z i j↔(M.le i d∧CBit M t W i j)∨(¬M.le i d∧j=r)):=by
  let ss:SEnv M:=fun _=>W
  let F:=basic_facts M HV ss
  let B:=suc M (carea M t D)
  let L:NTerm:=.add (.mul (.add (.var 2) .one) (.add (.var 0) .one)) .one
  obtain ⟨Z,hZ,hbits⟩:=(V0.comp_semantics M appendBit L (appendEnv M t d D r) ss).mp
    (HV _ (V0.Axiom.compOf L appendBit) (appendEnv M t d D r) ss)
  change M.le (M.length Z) B at hZ
  have hspec (k:M.Num)(hk:strict M k B):M.bit k Z↔AppendPred M t d D r k W:=
    (hbits k hk).trans (appendBit_exact M t d D r k W)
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

theorem capped_exists (M:Model)(H:Satisfies M V0.Axiom)(s:SEnv M)(b t u:M.Num):
    ∃v,M.le v t∧Recurrence M b t u v:=by
  let F:=basic_facts M H s
  rcases F.B10 (M.mul b u) t with h|h
  · exact ⟨M.mul b u,h,Or.inl ⟨h,rfl⟩⟩
  · exact ⟨t,le_refl F _,Or.inr ⟨h,rfl⟩⟩

theorem prefix_extend_one (M:Model)(HV:Satisfies M V0.Axiom)(b t d:M.Num)(W:M.Str)
    (h:PrefixClock M b t d W):∃Z:M.Str,PrefixClock M b t (suc M d) Z:=by
  let ss:SEnv M:=fun _=>W
  let F:=basic_facts M HV ss
  obtain ⟨_,_,ht,hstart,hrows,hstep⟩:=h
  obtain ⟨u,hu,hrow⟩:=hrows d (le_refl F _)
  have hub:= (hrow u hu).mpr rfl
  obtain ⟨r,hr,hrec⟩:=capped_exists M HV ss b t u
  let D:=suc M d
  obtain ⟨Z,hZ,hmark,hbit⟩:=physical_append M HV t d D r W
  have same (i j:M.Num)(hi:M.le i d)(hj:M.le j t):
      CBit M t Z i j↔CBit M t W i j := by
    rw [hbit i (le_suc F _ _ hi) j hj];simp [hi]
  have new (j:M.Num)(hj:M.le j t):CBit M t Z D j↔j=r:=by
    rw [hbit D (le_refl F _) j hj]
    simp [D,not_suc_le_self F d]
  refine ⟨Z,hZ,hmark,ht,(same _ _ (F.B9 _) ht).mpr hstart,?_,?_⟩
  · intro i hi
    rcases (le_suc_split F i d).mp hi with hid|he
    · obtain ⟨v,hv,hs⟩:=hrows i hid
      exact ⟨v,hv,fun j hj=>(same i j hid hj).trans (hs j hj)⟩
    · subst i
      exact ⟨r,hr,new⟩
  · intro i hi hlt a ha v hv hab hvb
    have hid:M.le i d:=(F.B11 _ _).mpr hlt
    by_cases hEq:i=d
    · subst i
      have he:a=u:=(hrow a ha).mp ((same d a (le_refl F _) ha).mp hab)
      have heV:v=r:=(new v hv).mp hvb
      rw [he,heV];exact hrec
    · have hlt':strict M i d:=⟨hid,hEq⟩
      exact hstep i hid hlt' a ha v hv ((same i a hid ha).mp hab)
        ((same (suc M i) v (suc_le_of_strict F _ _ hlt') hv).mp hvb)

theorem prefix_zero (M:Model)(HV:Satisfies M V0.Axiom)(b t:M.Num)(ht:M.le M.one t)(X:M.Str):
    ∃Z:M.Str,PrefixClock M b t M.zero Z:=by
  let ss:SEnv M:=fun _=>X
  let F:=basic_facts M HV ss
  let A:=carea M t M.zero
  have hA:A=suc M t:=by
    unfold A carea
    rw [show suc M M.zero=M.one by exact zero_add F HV ss _]
    rw [mul_comm F HV ss M.one, mul_oneI F HV ss]
  let p:Formula:=.or (.eq (.var 0) (.var 1)) (.eq (.var 0) .one)
  let L:NTerm:=.add (.var 0) .one
  obtain ⟨Z,hZ,hbits⟩:=(V0.comp_semantics M p L (fun _=>A) ss).mp
    (HV _ (V0.Axiom.compOf L p) (fun _=>A) ss)
  change M.le (M.length Z) (suc M A) at hZ
  have spec (j:M.Num)(hj:strict M j (suc M A)):M.bit j Z↔j=A∨j=M.one:=hbits j hj
  have hm:M.bit A Z:=(spec _ ((F.B11 _ _).mp (le_refl F _))).mpr (Or.inl rfl)
  have row (j:M.Num)(hj:M.le j t):CBit M t Z M.zero j↔j=M.one:=by
    have he:caddr M t M.zero j=j:=by unfold caddr;rw [zero_mul F HV ss,zero_add F HV ss]
    have hlt:strict M j A:=by rw [hA];exact (F.B11 _ _).mp hj
    unfold CBit;rw [he,spec _ (strict_le_trans F HV ss _ _ _ hlt (le_suc F _ _ (le_refl F _)))]
    simp [hlt.2]
  refine ⟨Z,F.B7 _ _ hZ (suc_le_of_strict F _ _ (F.L1 _ _ hm)),hm,ht,
    (row M.one ht).mpr rfl,?_,?_⟩
  · intro i hi
    have he:i=M.zero:=F.B7 _ _ hi (F.B9 _)
    subst i;exact ⟨M.one,ht,row⟩
  · intro i hi hlt
    exact False.elim (hlt.2 (F.B7 _ _ hi (F.B9 _)))

#print axioms appendBit_exact
#print axioms physical_append
#print axioms capped_exists
#print axioms prefix_extend_one
#print axioms prefix_zero
end G3502
