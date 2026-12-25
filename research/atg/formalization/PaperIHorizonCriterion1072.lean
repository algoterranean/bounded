import PaperIHorizonRecords1072

/-! Rev941 Paper I, Theorem 12.1: actual arbitrary-base arithmetic-initial
countermodel criterion. No chronology is removed: the ordinary polynomial
record constructor closes every retained pair and every retained input. -/
namespace ATG.PaperIHorizonCriterion1072
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.PaperIHorizonCut1072
open ATG.PaperIHorizonRecords1072 Filter
noncomputable section
set_option maxHeartbeats 2000000

theorem error_with_records (A:Spec)(p:Pair)(n:Nat)(hv:A.valid p)(he:err A p n):
    ∃ F C R, F.length=n ∧ A.trace p F C R ∧ ¬A.correct p F C R ∧
      C.length≤(size p+F.length)^A.degree ∧ R.length≤(size p+F.length)^A.degree := by
  obtain ⟨F,C,R,hF,htr,hbad⟩:=he
  obtain ⟨C',R',htr',hC,hR⟩:=A.complete p F hv
  exact ⟨F,C',R',hF,htr',fun hc=>hbad ((A.verdict_unique _ _ _ _ _ _ htr htr').mpr hc),hC,hR⟩

theorem uniform_H (A:Spec)(h:smallError A)(b:Base):H b A := by
  obtain ⟨d,hd⟩:=h
  intro E c hv
  have hs:∀ᶠ i in (U:Filter Nat),∃ F:Bits,∃ Y:Bits×Bits,
      F.length≤(size (wr E i,nr c i))^d ∧
      A.trace (wr E i,nr c i) F Y.1 Y.2 ∧ ¬A.correct (wr E i,nr c i) F Y.1 Y.2 ∧
      Y.1.length≤(size (wr E i,nr c i)+F.length)^A.degree ∧
      Y.2.length≤(size (wr E i,nr c i)+F.length)^A.degree :=
    hv.mono fun i hi=>by
      obtain ⟨n,hn,he⟩:=hd _ hi
      obtain ⟨F,C,R,hF,htr,hbad,hC,hR⟩:=error_with_records A _ n hi he
      exact ⟨F,(C,R),hF.symm ▸ hn,htr,hbad,hC,hR⟩
  obtain ⟨F,Y,hY⟩:=select _ hs
  let C:=fun i=>(Y i).1
  let R:=fun i=>(Y i).2
  have hF:RW b F:=rn_mono (rn_pow (parameter_retained E c) d) (hY.mono fun i h=>h.1)
  have hPow:RN b (fun i=>(size (wr E i,nr c i)+(F i).length)^A.degree):=
    rn_pow (rn_add (parameter_retained E c) hF) A.degree
  have hC:RW b C:=rn_mono hPow (hY.mono fun i h=>h.2.2.2.1)
  have hR:RW b R:=rn_mono hPow (hY.mono fun i h=>h.2.2.2.2)
  let f:=mkWord F hF
  let cc:=mkWord C hC
  let rr:=mkWord R hR
  have hrep:= (wr_mk F hF).and ((wr_mk C hC).and (wr_mk R hR))
  refine ⟨f,cc,rr,?_,?_⟩
  · exact (hY.and hrep).mono fun i h=>by
      change A.trace (wr E i,nr c i) (wr f i) (wr cc i) (wr rr i)
      dsimp [f,cc,rr]
      rw [h.2.1,h.2.2.1,h.2.2.2]
      exact h.1.2.1
  · intro hh
    have hfalse:∀ᶠ i in (U:Filter Nat),False :=
      ((hY.and hrep).and hh).mono fun i h=>by
        have hg:=h.2
        change A.correct (wr E i,nr c i) (wr f i) (wr cc i) (wr rr i) at hg
        dsimp [f,cc,rr] at hg
        rw [h.1.2.1,h.1.2.2.1,h.1.2.2.2] at hg
        exact h.1.1.2.2.1 hg
    exact Filter.eventually_const.mp hfalse

def goodPairs (A:Spec)(h:standardH A)(hn:¬smallError A):Nat→Pair :=
  fun i=>Classical.choose (choose_large A h hn i)
theorem goodPairs_spec (A:Spec)(h:standardH A)(hn:¬smallError A)(i:Nat):
    A.valid (goodPairs A h hn i) ∧ i+2<size (goodPairs A h hn i) ∧
    PaperI.CorrectThrough (err A) (goodPairs A h hn i) ((size (goodPairs A h hn i))^i) :=
  Classical.choose_spec (choose_large A h hn i)

def goodBase (A:Spec)(h:standardH A)(hn:¬smallError A):Base where
  seq:=fun i=>size (goodPairs A h hn i)
  large k:=(eventually_above k).mono fun i hi=>by have h:= (goodPairs_spec A h hn i).2.1;omega

theorem goodBase_T (A:Spec)(h:standardH A)(hn:¬smallError A):T (goodBase A h hn) A := by
  let p:=goodPairs A h hn
  let b:=goodBase A h hn
  let e:=fun i=>(p i).1
  let c:=fun i=>(p i).2
  have he:RW b e:=rn_mono (rn_base b) (Filter.Eventually.of_forall fun i=>by change (p i).1.length≤size (p i);unfold size;omega)
  have hc:RN b c:=rn_mono (rn_base b) (Filter.Eventually.of_forall fun i=>by change (p i).2≤size (p i);unfold size;omega)
  let E:=mkWord e he
  let cc:=mkNum c hc
  have hv:valid A E cc:=(valid_mk A e c he hc).mpr (Filter.Eventually.of_forall fun i=>(goodPairs_spec A h hn i).1)
  refine ⟨E,cc,hv,?_⟩
  intro F
  obtain ⟨C,R,hr⟩:=complete_cut A E cc F hv
  refine ⟨C,R,hr,?_⟩
  obtain ⟨k,hk⟩:=(rw_iff b (wr F)).mp (wr_ret F)
  have hp:= (wr_mk e he).and (nr_mk c hc)
  exact (((hr.and hp).and hk).and (eventually_above k)).mono fun i hi=>by
    have ht:=hi.1.1.1
    have hh:=hi.1.1.2
    change A.trace (wr E i,nr cc i) (wr F i) (wr C i) (wr R i) at ht
    dsimp [E,cc] at ht
    rw [hh.1,hh.2] at ht
    change A.trace (p i) _ _ _ at ht
    change A.correct (wr E i,nr cc i) (wr F i) (wr C i) (wr R i)
    dsimp [E,cc]
    rw [hh.1,hh.2]
    change A.correct (p i) _ _ _
    by_contra hbad
    have herr:err A (p i) (wr F i).length:=⟨wr F i,wr C i,wr R i,rfl,ht,hbad⟩
    have hgood:=(goodPairs_spec A h hn i).2
    have hpow:(b.seq i)^k≤(size (p i))^i:=Nat.pow_le_pow_right (by change 0<size (p i);unfold size;omega) (by omega)
    exact hgood.2 _ (hi.1.2.trans hpow) herr

/-- All three conditions are genuinely equivalent in the stated canonical
length-initial class.  The same H and T quantify represented actual full
candidate/reference records; no nonproof outside this class is asserted. -/
theorem exact_horizon_criterion (A:Spec)(h:standardH A):
    ((∃ b:Base,T b A) ↔ (∃ b:Base,¬H b A)) ∧
    ((∃ b:Base,¬H b A) ↔ ¬smallError A) := by
  have h1:(∃ b:Base,T b A)→∃ b:Base,¬H b A:=fun ⟨b,ht⟩=>⟨b,T_not_H ht⟩
  have h2:(∃ b:Base,¬H b A)→¬smallError A:=fun ⟨b,hh⟩ hs=>hh (uniform_H A hs b)
  have h3:¬smallError A→∃ b:Base,T b A:=fun hn=>⟨goodBase A h hn,goodBase_T A h hn⟩
  exact ⟨⟨h1,fun h=>h3 (h2 h)⟩,⟨h2,fun h=>h1 (h3 h)⟩⟩

#print axioms error_with_records
#print axioms uniform_H
#print axioms goodBase_T
#print axioms exact_horizon_criterion
end
end ATG.PaperIHorizonCriterion1072
