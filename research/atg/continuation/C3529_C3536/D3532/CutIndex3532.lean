import DecodeSlot3372
import FloorWatch3527
import PhysicalGrowth3338
import SourceTrack3503
namespace ATG.PAResearch.D3532
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3372 ATG.PAResearch.L3338 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
noncomputable def cutMid3532(h:A.α):A.α:=A.add (num M 12) (A.mul (num M 6) h)
noncomputable def cutQ3532(h:A.α):A.α:=A.add (cutMid3532 A P h) (num M 4)
noncomputable def roundOrd3532(j:A.α)(p:Nat):A.α:=A.add (num M 12) (A.add (A.mul (num M 6) j) (num M p))
noncomputable def tailOrd3532(h:A.α)(p:Nat):A.α:=A.add (cutMid3532 A P h) (num M p)
include P in
theorem numeralLt3532 (i j:Nat)(h:i<j):ltP A (num M i) (num M j):=by
 cases j with
 | zero=>omega
 | succ j=>
   rw [numSucc2973 A P j]
   exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
include P in
theorem roundRange3532(h j:A.α)(p:Nat)(hj:ltP A j h)(hp:p<6):
 leP A (num M 12) (roundOrd3532 A P j p) ∧ ltP A (roundOrd3532 A P j p) (cutMid3532 A P h):=by
 unfold roundOrd3532 cutMid3532
 refine ⟨add_ge_left A _ _,?_⟩
 apply add_lt_mono_left A C
 have he:ltP A (A.add (A.mul (num M 6) j) (num M p)) (A.mul (num M 6) (A.succ j)):=by
   rw [(C).mulS]
   exact add_lt_mono_left A C _ _ _ (numeralLt3532 A P _ _ hp)
 exact lt_le_trans A C _ _ _ he (mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hj))
include P in
theorem roundOrdInject3532(j j':A.α)(p p':Nat)(hp:p<6)(hp':p'<6)
 (he:roundOrd3532 A P j p=roundOrd3532 A P j' p'):j=j'∧p=p':=by
 unfold roundOrd3532 at he
 have he':=add_cancel_left A C _ _ _ he
 have h1:DivRel A (A.add (A.mul (num M 6) j) (num M p)) (num M 6) j (num M p):=⟨rfl,numeralLt3532 A P _ _ hp⟩
 have h2:DivRel A (A.add (A.mul (num M 6) j) (num M p)) (num M 6) j' (num M p'):=⟨he',numeralLt3532 A P _ _ hp'⟩
 obtain ⟨hj,hp⟩:=div_unique A C _ _ _ _ _ _ h1 h2
 exact ⟨hj,numInj2981 A P hp⟩
include P in
theorem tailRange3532(h:A.α)(p:Nat)(hp:p<4):
 leP A (cutMid3532 A P h) (tailOrd3532 A P h p)∧ltP A (tailOrd3532 A P h p) (cutQ3532 A P h):=by
 unfold tailOrd3532 cutQ3532
 exact ⟨add_ge_left A _ _,add_lt_mono_left A C _ _ _ (numeralLt3532 A P _ _ hp)⟩
include P in
theorem cutCover3532(h s:A.α)(hs:ltP A s (cutQ3532 A P h)):
 (∃p:Nat,p<12∧s=num M p)∨
 (∃j:A.α,∃p:Nat,ltP A j h∧p<6∧s=roundOrd3532 A P j p)∨
 (∃p:Nat,p<4∧s=tailOrd3532 A P h p):=by
 by_cases hlo:ltP A s (num M 12)
 · exact Or.inl (finiteLt3372 A P s 12 hlo)
 · obtain ⟨k,hk⟩:=not_lt_le A C _ _ hlo
   by_cases hm:ltP A k (A.mul (num M 6) h)
   · obtain ⟨j,p,hj,hp,hkp,_⟩:=boundedRadix3372 A P k h 6 (by decide) hm
     exact Or.inr (Or.inl ⟨j,p,hj,hp,by unfold roundOrd3532;rw [←hkp,hk]⟩)
   · obtain ⟨r,hr⟩:=not_lt_le A C _ _ hm
     have hs':s=A.add (cutMid3532 A P h) r:=by
       unfold cutMid3532
       rw [add_assoc A C,hr,hk]
     have hb:ltP A r (num M 4):=by
       by_contra hn
       have hh:=add_mono_left A C _ _ (cutMid3532 A P h) (not_lt_le A C _ _ hn)
       rw [←hs'] at hh
       exact lt_not_le A C _ _ hs hh
     obtain ⟨p,hp,he⟩:=finiteLt3372 A P r 4 hb
     exact Or.inr (Or.inr ⟨p,hp,by unfold tailOrd3532;rw [←he,←hs']⟩)
include P in
theorem roundParity3532(j:A.α):
 ∃z:A.α,∃p:Nat,p<2∧j=A.add (A.mul (num M 2) z) (num M p)∧
   ∀z' p',p'<2→j=A.add (A.mul (num M 2) z') (num M p')→z'=z∧p'=p:=by
 obtain ⟨q,r,hr⟩:=div_exists A C j (num M 2) (numeralLt3532 A P 0 2 (by decide))
 obtain ⟨p,hp,he⟩:=finiteLt3372 A P r 2 hr.2
 refine ⟨q,p,hp,hr.1.trans (congrArg (A.add (A.mul (num M 2) q)) he),?_⟩
 intro q' p' hp' he'
 obtain ⟨a,b⟩:=div_unique A C _ _ _ _ _ _ ⟨he',numeralLt3532 A P _ _ hp'⟩ hr
 exact ⟨a,numInj2981 A P (b.trans he)⟩
def cutNatT3532 : Nat→PATerm
 | 0=>.zero
 | n+1=>.succ (cutNatT3532 n)
include P in
theorem cutNatExact3532 (n:Nat)(ρ:A.Env):Arithmetic.teval E ρ (cutNatT3532 n)=num M n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   change A.succ (Arithmetic.teval E ρ (cutNatT3532 n))=num M (n+1)
   rw [ih,numSucc2973 A P]
def cutGuardEnv3532(s h j:A.α):A.Env:=fun i=>if i=0 then s else if i=1 then h else j
def cutRoundGuardD3532(p parity:Nat):DFormula:=
 dand (dlt (.var 2) (.var 1))
  (dand (.eq (.var 0) (.add (cutNatT3532 12) (.add (.mul (cutNatT3532 6) (.var 2)) (cutNatT3532 p))))
    (.ex (.eq (.var 3) (.add (.mul (cutNatT3532 2) (.var 0)) (cutNatT3532 parity)))))
include P in
theorem cutRoundGuardExact3532(s h j:A.α)(p parity:Nat):
 Arithmetic.feval E (cutGuardEnv3532 A s h j) (cutRoundGuardD3532 p parity)↔
   ltP A j h∧s=roundOrd3532 A P j p∧∃z,j=A.add (A.mul (num M 2) z) (num M parity):=by
 let ρ:=cutGuardEnv3532 A s h j
 unfold cutRoundGuardD3532
 rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
 change (ltP A j h ∧ s=A.add (Arithmetic.teval E ρ (cutNatT3532 12))
   (A.add (A.mul (Arithmetic.teval E ρ (cutNatT3532 6)) j) (Arithmetic.teval E ρ (cutNatT3532 p))) ∧
   ∃z,j=A.add (A.mul (Arithmetic.teval E (Arithmetic.push z ρ) (cutNatT3532 2)) z)
    (Arithmetic.teval E (Arithmetic.push z ρ) (cutNatT3532 parity)))↔_
 simp only [cutNatExact3532 A P,roundOrd3532]
 rfl
include P in
theorem cutNext3532(h j:A.α)(hj:ltP A j h):
 (A.succ j=h∧ltP A (tailOrd3532 A P h 0) (cutQ3532 A P h))∨
 (ltP A (A.succ j) h∧ltP A (roundOrd3532 A P (A.succ j) 0) (cutQ3532 A P h)):=by
 have hh:leP A (A.succ j) h:=(succ_le_lt A C _ _).mpr hj
 rcases (le_lt_or_eq A C _ _).mp hh with hh|he
 · exact Or.inr ⟨hh,lt_le_trans A C _ _ _ (roundRange3532 A P _ _ _ hh (by decide)).2 (add_ge_left A _ _)⟩
 · exact Or.inl ⟨he,(tailRange3532 A P _ _ (by decide)).2⟩
noncomputable def globalCut3532(s:A.α):A.α:=A.add (num M 2202) s
noncomputable def globalQ3532(h:A.α):A.α:=globalCut3532 A P (cutQ3532 A P h)
include P in
theorem globalCutRange3532(h s:A.α)(hs:ltP A s (cutQ3532 A P h)):
 leP A (num M 2202) (globalCut3532 A P s)∧ltP A (globalCut3532 A P s) (globalQ3532 A P h):=by
 exact ⟨add_ge_left A _ _,add_lt_mono_left A C _ _ _ hs⟩
noncomputable def roundCost3532(x q:A.α):A.α:=
 A.add (num M 5) (A.add (A.mul (num M 3) x) (A.mul (num M 3) q))
include P in
theorem roundPotential3532(x m q r:A.α)(hm:leP A (num M 2) m)(hd:DivRel A x m q r):
 leP A (A.add (roundCost3532 A P x q) (A.mul (num M 9) q)) (A.add (num M 5) (A.mul (num M 9) x)):=by
 have hTwo:leP A (A.mul (num M 2) q) x:=by
   have h:=mul_mono_left A C _ _ q hm
   rw [mul_comm A C q (num M 2),mul_comm A C q m] at h
   exact le_trans A C _ _ _ h (div_bound A C _ _ _ _ hd).1
 have hTwelve:leP A (A.mul (num M 12) q) (A.mul (num M 6) x):=by
   have hh:=mul_mono_left A C _ _ (num M 6) hTwo
   rw [←mul_assoc A C,←numMul2981 A P 6 2] at hh
   exact hh
 have hh:=add_mono_left A C _ _ (A.mul (num M 3) x) hTwelve
 have h3:A.add (A.mul (num M 3) x) (A.mul (num M 6) x)=A.mul (num M 9) x:=by
   rw [←add_mul A C,←numAdd2973 A P 3 6]
 rw [h3] at hh
 have he:A.add (roundCost3532 A P x q) (A.mul (num M 9) q)=
     A.add (num M 5) (A.add (A.mul (num M 3) x) (A.mul (num M 12) q)):=by
   unfold roundCost3532
   rw [add_assoc A C,add_assoc A C (A.mul (num M 3) x),
      ←add_mul A C,←numAdd2973 A P 3 9]
 rw [he]
 exact add_mono_left A C _ _ _ hh
include P in
theorem divideLaneAdvance3532(q b n T i rid e W j old:A.α)
 (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)
 (hw:workI M q b n T i rid e W)(ho:leP A old T)
 (hHead:(M).bit (headAtI M q b n T i j old) W)
 (hOld:pairAtI M W (cellAtI M q b n T i j old) (M).one)
 (hWrite:pairAtI M e (actionAtI M q b rid j) (M).one)
 (hMove:pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) j)) (num M 2)):
 leP A (sc M old) T ∧ (M).bit (headAtI M q b n T (sc M i) j (sc M old)) W ∧
 ∀p v,leP A p T→pairAtI M W (cellAtI M q b n T i j p) v→
   pairAtI M W (cellAtI M q b n T (sc M i) j p) v:=by
 obtain ⟨hn,hh,hw',hk⟩:=overwriteRight3338 A P q b n T i rid e W j old (M).one hj hs hw ho hHead hWrite hMove
 refine ⟨hn,hh,?_⟩
 intro p v hp hv
 by_cases he:p=old
 · subst p
   have he:=pairUnique3229 A P W _ _ _ hv hOld
   rw [he]
   exact hw'
 · obtain ⟨h0,h1⟩:=hk p hp he
   unfold pairAtI at hv ⊢
   rw [←h0,←h1]
   exact hv
#print axioms roundPotential3532
#print axioms divideLaneAdvance3532
#print axioms numeralLt3532
#print axioms roundRange3532
#print axioms roundOrdInject3532
#print axioms tailRange3532
#print axioms cutCover3532
#print axioms roundParity3532
#print axioms cutNatExact3532
#print axioms cutRoundGuardExact3532
#print axioms cutNext3532
#print axioms globalCutRange3532
end ATG.PAResearch.D3532
