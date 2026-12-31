import ClockChoice3261
import RowPlan3237
namespace ATG.PAResearch.L3269
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

structure RowEqual3269(q b n T Z i W V:A.α):Prop where
  state:∀s,leP A s (sc M q)→((M).bit (stateAtI M q b n T i s) W↔(M).bit (stateAtI M q b n Z i s) V)
  input:∀s,leP A s (sc M n)→((M).bit (inputAtI M q b n T i s) W↔(M).bit (inputAtI M q b n Z i s) V)
  head:∀j p,ltP A j (num M 5)→leP A p Z→((M).bit (headAtI M q b n T i j p) W↔(M).bit (headAtI M q b n Z i j p) V)
  cell:∀j p,ltP A j (num M 5)→leP A p Z→
    ((M).bit (cellAtI M q b n T i j p) W↔(M).bit (cellAtI M q b n Z i j p) V)∧
    ((M).bit (sc M (cellAtI M q b n T i j p)) W↔(M).bit (sc M (cellAtI M q b n Z i j p)) V)

include P in
theorem equalHot3269(B s t:A.α)(f g:A.α→Prop)
    (hs:leP A s B)(ht:leP A t B)
    (hf:∀j,leP A j B→(f j↔j=s))(hg:∀j,leP A j B→(g j↔j=t))
    (hfg:∀j,leP A j B→(f j↔g j)):s=t:=
  (hg s hs).mp ((hfg s hs).mp ((hf s hs).mpr rfl))

include P in
theorem shapeHot3269(B s t:A.α)(f g:A.α→Prop)
    (hs:leP A s B)(ht:leP A t B)
    (hf:∃x,leP A x B∧∀j,leP A j B→(f j↔j=x))
    (hg:∃x,leP A x B∧∀j,leP A j B→(g j↔j=x))
    (hfs:f s)(hgt:g t)(he:s=t):∀j,leP A j B→(f j↔g j):=by
  obtain ⟨x,hx,hx'⟩:=hf
  obtain ⟨y,hy,hy'⟩:=hg
  have ex:s=x:=(hx' s hs).mp hfs
  have ey:t=y:=(hy' t ht).mp hgt
  subst x;subst y;subst t
  exact fun j hj=>(hx' j hj).trans (hy' j hj).symm

include P in
theorem pairBits3269(W V a b x:A.α)(h:pairAtI M W a x)(h':pairAtI M V b x):
    ((M).bit a W↔(M).bit b V)∧((M).bit (sc M a) W↔(M).bit (sc M b) V):=by
  rcases h with ⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩ <;>
    rcases h' with ⟨hx,h0',h1'⟩|⟨hx,h0',h1'⟩|⟨hx,h0',h1'⟩
  all_goals try {exact ⟨by tauto,by tauto⟩}
  all_goals exfalso
  all_goals simp only [show (M).one=oneA A from rfl,numTwo2965 A P] at hx
  all_goals first
    | exact pos_ne_zero A C _ (succ_pos A C _) hx.symm
    | exact pos_ne_zero A C _ (succ_pos A C _) hx
    | exact ((strictPA3085 A P _ _).mpr (lt_self_succ A C (oneA A))).2 hx
    | exact ((strictPA3085 A P _ _).mpr (lt_self_succ A C (oneA A))).2 hx.symm

include P in
theorem rowZero3269(q b n T Z e W V F:A.α)
    (h:PrefixGood3253 A P q b n T T e W F)(h':PrefixGood3253 A P q b n Z Z e V F)
    (hz:leP A Z T):RowEqual3269 A P q b n T Z A.zero W V:=by
  have hs:=h.shape A.zero (zero_le A C _)
  have hs':=h'.shape A.zero (zero_le A C _)
  have h0:=(initialExact3029 M q b n T e W F).mp h.init
  have h0':=(initialExact3029 M q b n Z e V F).mp h'.init
  refine ⟨shapeHot3269 A P _ _ _ _ _ (zero_le A C _) (zero_le A C _) hs.1 hs'.1 h0.1 h0'.1 rfl,
    shapeHot3269 A P _ _ _ _ _ (zero_le A C _) (zero_le A C _) hs.2.1 hs'.2.1 h0.2.1 h0'.2.1 rfl,?_,?_⟩
  · intro j p hj hp
    have hJ:ltI M j (num M 5):=(strictPA3085 A P _ _).mpr hj
    obtain ⟨s,_,hst,hst'⟩:=(hs.2.2 j (lt_le A _ _ hj) hJ).1
    obtain ⟨s',_,hsz,hsz'⟩:=(hs'.2.2 j (lt_le A _ _ hj) hJ).1
    have eq:A.zero=s:=(hst' _ (zero_le A C _)).mp (h0.2.2 j (lt_le A _ _ hj) hJ).1
    have eq':A.zero=s':=(hsz' _ (zero_le A C _)).mp (h0'.2.2 j (lt_le A _ _ hj) hJ).1
    rw [←eq] at hst'
    rw [←eq'] at hsz'
    exact (hst' p (le_trans A C _ _ _ hp hz)).trans (hsz' p hp).symm
  · intro j p hj hp
    exact pairBits3269 A P W V _ _ A.zero
      ((h0.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).2 p (le_trans A C _ _ _ hp hz))
      ((h0'.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).2 p hp)

include P in
theorem readCopies3269(q b n T Z i j x y W V:A.α)
    (h:RowEqual3269 A P q b n T Z i W V)
    (hs:shapeI2997 M q b n T i W)
    (hi:leP A i Z)(hz:leP A Z T)(hj:ltP A j (num M 5))
    (hx:readI M q b n T i j x W)(hy:readI M q b n Z i j y V):x=y:=by
  obtain ⟨p,hp,hp',hx⟩:=hx
  obtain ⟨p',hq,hq',hy⟩:=hy
  have hpz:=headWithin3261 A P q b n T Z i W j p hi hz hs hj hp hp'
  obtain ⟨s,_,_,hh⟩:=(hs.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
  have eq:p=s:=(hh p hp).mp hp'
  have eq':p'=s:=(hh p' (le_trans A C _ _ _ hq hz)).mp ((h.head j p' hj hq).mpr hq')
  have hpq:p=p':=eq.trans eq'.symm
  rw [←hpq] at hy
  obtain ⟨h0,h1⟩:=h.cell j p hj hpz
  exact pairUnique3229 A P V _ x y ((pairTransport3245 A P W V _ _ x h0 h1).mp hx) hy

#print axioms equalHot3269
#print axioms shapeHot3269
#print axioms pairBits3269
#print axioms rowZero3269
#print axioms readCopies3269
end ATG.PAResearch.L3269
