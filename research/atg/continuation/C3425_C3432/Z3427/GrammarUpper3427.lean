import GrammarMax3423
namespace ATG.PAResearch.Z3427
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.ROOT3423
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem nvInj3427:Function.Injective (nv M):=by
  intro i j h
  rw [numNV3085 A P,numNV3085 A P] at h
  exact numInj2981 A P h

include P in
theorem namePlusTwo3427(name:A.α):
    A.add name (nv M 2)=A.succ (A.succ name):=by
  rw [numNV3085 A P,numSucc2973 A P 1,numSucc2973 A P 0,
    show num M 0=A.zero from rfl,(C).addS,(C).addS,(C).add0]

-- Every genuine nonempty stroke block belongs to the interior of one
-- actual literal; its length is bounded by that literal's name+1.
include P in
theorem strokeBlockOwner3427(F N s l:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hpos:ltP A A.zero l)(hend:leP A (A.add s l) N)
    (hb:StrokeBlock A (RawStroke3423 A P F) s l):
    ∃name,Name3331 (GlobalRawCode M F N) name ∧ leP A l (A.succ name):=by
  let R:=GlobalRawCode M F N
  have hs:RawStroke3423 A P F s:=by
    have hh:=hb A.zero hpos
    rw [(C).add0] at hh
    exact hh
  have hsl:ltP A s (A.add s l):=by
    have hh:=add_lt_mono_left A C _ _ s hpos
    rwa [(C).add0] at hh
  have hsN:ltP A s N:=lt_le_trans A C _ _ _ hsl hend
  have hs4:R s (nv M 4):=strokeHasCode3423 A P F N s hg hsN hs
  obtain ⟨b,k,hk,hbs,hbk,hBN,hcl⟩:=hg.2 s ((strictPA3085 A P _ _).mpr hsN)
  obtain ⟨j,hj⟩:=hbs
  have hjk:ltP A j k:=by
    apply add_lt_cancel_left A C j k b
    rw [hj]
    exact (strictPA3085 A P _ _).mp hbk
  let Q:=RawWindowCode M R b k
  have hsQ:Q j (nv M 4):=by
    refine ⟨(strictPA3085 A P _ _).mpr hjk,?_⟩
    change R (A.add b j) (nv M 4)
    rwa [hj]
  obtain ⟨hQ,endp,hendp,hopen,hclose,hCover⟩:=hcl
  have howner:∃i name p,RawLiteralI M Q i name p∧strict M A.zero i∧
      leP A i j∧leP A j (A.add i (A.add name (nv M 2)))∧strict M (A.add i (A.add name (nv M 2))) endp:=by
    rcases hCover j (nv M 4) hsQ with h|h|h
    · exact False.elim ((by decide : (4:Nat)≠0) (nvInj3427 A P (h.2.trans (show A.zero=nv M 0 from rfl))))
    · have h1:nv M 1=(M).one:=by rw [numNV3085 A P];exact zero_add A C _
      exact False.elim ((by decide : (4:Nat)≠1) (nvInj3427 A P (h.2.trans h1.symm)))
    · exact h
  obtain ⟨i,name,p,hl,hi,hij,hje,hle⟩:=howner
  let e:=A.add i (A.add name (nv M 2))
  have ht:Q e (nv M 5):=hl.2.1
  have hneq:i≠j:=by
    intro he
    subst j
    rcases hl.1 with ⟨_,hSign⟩|⟨_,hSign⟩
    · exact (by decide : (4:Nat)≠3) (nvInj3427 A P (hQ.2.2 _ _ _ hsQ hSign))
    · exact (by decide : (4:Nat)≠2) (nvInj3427 A P (hQ.2.2 _ _ _ hsQ hSign))
  have hij':ltP A i j:=(strictPA3085 A P _ _).mp ⟨hij,hneq⟩
  obtain ⟨d,hd⟩:=hje
  have hDist:A.add s d=A.add b e:=by
    rw [←hj,add_assoc A C,hd]
  have hBound:leP A l d:=by
    apply not_lt_le A C _ _
    intro hlt
    have hstroke:=hb d hlt
    rw [hDist] at hstroke
    exact (by decide : (5:Nat)≠4) ((strokeCodeExact3423 A P F N (A.add b e) 5 ht.2).mp hstroke)
  obtain ⟨u,hu⟩:=hij'
  have he:A.add u d=A.succ name:=by
    have hh:A.add (A.add i (A.succ u)) d=A.add i (A.add name (nv M 2)):=by rw [hu,hd]
    rw [add_assoc A C] at hh
    have he':A.add (A.succ u) d=A.add name (nv M 2):=add_cancel_left A C _ _ _ hh
    rw [succ_add A C,namePlusTwo3427 A P] at he'
    exact (C).inj _ _ he'
  have hdname:leP A d (A.succ name):=he ▸ add_ge_right A C _ _
  exact ⟨name,⟨b,k,i,p,⟨hQ,endp,hendp,hopen,hclose,hCover⟩,hl⟩,le_trans A C _ _ _ hBound hdname⟩

include P in
theorem strokeBlockUpper3427(F N cap s l:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hend:leP A (A.add s l) N)(hb:StrokeBlock A (RawStroke3423 A P F) s l):
    leP A l (A.succ cap):=by
  rcases zero_or_succ A C l with he|⟨k,he⟩
  · subst l;exact zero_le A C _
  · have hp:ltP A A.zero l:=he.symm ▸ succ_pos A C _
    obtain ⟨name,hn,hbound⟩:=strokeBlockOwner3427 A P F N s l hg hp hend hb
    have hc:leP A name cap:=hcap.1 name hn
    have hs:leP A (A.succ name) (A.succ cap):=(succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr hc)
    exact le_trans A C _ _ _ hbound hs

include P in
theorem maxNameUpper3427(F N cap mx:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hm:MaxRun A (RawStroke3423 A P F) N mx):leP A mx (A.succ cap):=by
  obtain ⟨s,he,hb⟩:=hm.1
  exact strokeBlockUpper3427 A P F N cap s mx hg hcap he hb

include P in
theorem maxNameExact3427(F N cap mx:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hm:MaxRun A (RawStroke3423 A P F) N mx):mx=A.succ cap:=
  le_antisymm A C _ _ (maxNameUpper3427 A P F N cap mx hg hcap hm) (maxNameLower3423 A P F N cap mx hcap hm)

#print axioms nvInj3427
#print axioms namePlusTwo3427
#print axioms strokeBlockOwner3427
#print axioms strokeBlockUpper3427
#print axioms maxNameUpper3427
#print axioms maxNameExact3427
end ATG.PAResearch.Z3427
