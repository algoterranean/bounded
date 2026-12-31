import LivePatch3245
import RankCopies3237
namespace ATG.PAResearch.L3253
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem rankOffset3253(q b z j:A.α)(hz:leP A z (A.succ q))(hj:ltP A j b):
    ltP A (A.add (A.mul z b) j) (rankSize2965 A P q b):=by
  have hlt:ltP A z (A.succ (A.succ q)):=(lt_succ_le A C _ _).mpr hz
  have h:=rowAddrBound2965 A P A.zero b (A.succ (A.succ q)) z j hlt hj
  unfold rowAddr2965 at h;rw [zero_add A C,zero_add A C] at h
  unfold rankSize2965
  rw [←qSize2973, qSizeSucc3245 A P,scEq3005 A P]
  exact h
include P in
theorem rankLocalKeep3253(q b W V:A.α)(h:RankLocal3229 A P q b W)
    (hlen:leP A (rankSize2965 A P q b) ((M).length V))
    (hkeep:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W)):
    RankLocal3229 A P q b V:=by
  have hR:rankSize2965 A P q b=A.mul (A.succ (A.succ q)) b:=by
    unfold rankSize2965
    change A.mul (qSize2973 A P q) b=_
    rw [qSizeSucc3245 A P,scEq3005 A P]
  have zeroB:leP A A.zero (A.succ q):=zero_le A C _
  have qB:leP A (A.succ q) (A.succ q):=le_refl A C _
  have hb:ltP A A.zero b:=lt_le_trans A C _ _ _ (succ_pos A C A.zero) h.2.1
  have h0(j:A.α)(hj:ltP A j b):ltP A j (rankSize2965 A P q b):=by
    have ht:=rankOffset3253 A P q b A.zero j zeroB hj
    rwa [zero_mul A C,zero_add A C] at ht
  have htop:ltP A (A.mul (A.succ q) b) (rankSize2965 A P q b):=by
    have ht:=rankOffset3253 A P q b (A.succ q) A.zero qB hb
    rwa [(C).add0] at ht
  refine ⟨hR ▸ hlen,h.2.1,fun j hj hbit=>h.2.2.1 j hj ((hkeep j (h0 j hj)).mp hbit),
      (hkeep _ htop).mpr h.2.2.2.1,?_⟩
  intro i hi
  obtain ⟨p,hp,h0',h1',hpre,hpost⟩:=h.2.2.2.2 i hi
  have hiB:leP A i (A.succ q):=lt_le A _ _ hi
  have hiB':leP A (A.succ i) (A.succ q):=(succ_le_lt A C _ _).mpr hi
  have same(z j:A.α)(hz:leP A z (A.succ q))(hj:ltP A j b):=
    hkeep (A.add (A.mul z b) j) (rankOffset3253 A P q b z j hz hj)
  refine ⟨p,hp,fun hv=>h0' ((same i p hiB hp).mp hv),(same (A.succ i) p hiB' hp).mpr h1',?_,?_⟩
  · intro j hj hjp
    exact (same i j hiB hj).trans ((hpre j hj hjp).trans (same (A.succ i) j hiB' hj).symm)
  · intro j hj hpj
    exact ⟨(same i j hiB hj).mpr (hpost j hj hpj).1,fun hv=>(hpost j hj hpj).2 ((same (A.succ i) j hiB' hj).mp hv)⟩

include P in
theorem fullCodeKeep3253(q b e W V:A.α)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else W) (fullCodeFormula .decision))
    (hkeep:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W)):
    Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else V) (fullCodeFormula .decision):=by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_ ,h.2.2.2.2.2.2⟩
  have hh:=h.2.2.2.2.2.1
  simp [fullCodeFormula,Eval,evalTerm,all,existsN,free,len,le,lt,bit,
    PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,evalNumeral,push,
    fields,tapes,scans,←iff_iff_implies_and_implies,add_assoc A C] at hh ⊢
  intro r hr hne
  obtain ⟨z,hz,hDest⟩:=hh r hr hne
  refine ⟨z,hz,?_⟩
  intro j hj hne'
  have hz':leP A z (A.succ q):=by
    change leP A z (A.add q (oneA A)) at hz
    rwa [add_one A C] at hz
  have hj':ltP A j b:=(strictPA3085 A P _ _).mp ⟨hj,hne'⟩
  exact (hDest j hj hne').trans ((hkeep _ (rankOffset3253 A P q b z j hz' hj')).symm)
include P in
theorem staticKeep3253(q b e W V:A.α)(h:Static3229 A P q b e W)
    (hlen:leP A (rankSize2965 A P q b) ((M).length V))
    (hkeep:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W)):
    Static3229 A P q b e V:=by
  have hR:=h.1
  rw [renameSformula_eval] at hR
  have hh:=rankLocalKeep3253 A P q b W V ((rankExact3229 A P q b W).mp hR) hlen hkeep
  refine ⟨?_,fullCodeKeep3253 A P q b e W V h.2 hkeep⟩
  change Eval M _ _ (renameSformula (fun _=>1) rankFormula)
  rw [renameSformula_eval]
  exact (rankExact3229 A P q b V).mpr hh
#print axioms rankOffset3253
#print axioms rankLocalKeep3253
#print axioms fullCodeKeep3253
#print axioms staticKeep3253
end ATG.PAResearch.L3253
