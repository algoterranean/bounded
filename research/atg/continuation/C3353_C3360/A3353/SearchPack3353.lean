import StaticKeep3253
namespace ATG.PAResearch.A3353
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2549 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Header base is q+1; within it exactly q ones followed by zero.
-- The first common parameter ρ(0) is the internal q.
def searchHeadD : DFormula := .neg (.eq (.var 0) (.var 1))

include P in
theorem searchHeadExact (q a:A.α)(ρ:A.Env)(hq:ρ 0=q):
    feval E (Arithmetic.push a ρ) searchHeadD ↔ a≠q:=by
  change (a≠ρ 0)↔_
  rw [hq]

-- Literal dimensions and physical code addresses for TWO-work search, not decision.
noncomputable def cnt (q:A.α) := A.mul q (num M 36)
noncomputable def stride (b:A.α) := A.add b (num M 12)
noncomputable def area (q b:A.α) := A.add (A.succ q) (A.mul (cnt A P q) (stride A P b))
noncomputable def addr (q b r j:A.α) := rowAddr2965 A (A.succ q) (stride A P b) r j
noncomputable def actionLocal (b j:A.α) := A.add b (A.mul (num M 2) j)

include P in
theorem destFit (b j:A.α)(hj:ltP A j b):ltP A j (stride A P b):=
  lt_le_trans A C _ _ _ hj (add_ge_left A _ _)

include P in
theorem actionFit (b j:A.α)(hj:ltP A j (num M 6)):
    ltP A (actionLocal A P b j) (stride A P b)∧
    ltP A (A.succ (actionLocal A P b j)) (stride A P b):=by
  have h:=mul_mono_left A C _ _ (num M 2) ((succ_le_lt A C _ _).mpr hj)
  rw [show A.mul (num M 2) (num M 6)=num M 12 from (numMul2981 A P 2 6).symm] at h
  rw [(C).mulS] at h
  have h' : ltP A (A.succ (A.mul (num M 2) j)) (A.add (A.mul (num M 2) j) (num M 2)):=by
    rw [show num M 2=A.succ (A.succ A.zero) by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl]
    rw [(C).addS,(C).addS,(C).add0]
    exact lt_self_succ A C _
  have ht:=lt_le_trans A C _ _ _ h' h
  unfold actionLocal stride
  have hb:=add_lt_mono_left A C _ _ b ht
  rw [(C).addS] at hb
  exact ⟨lt_trans A C _ _ _ (lt_self_succ A C _) hb,hb⟩

-- Literal internal row formula f, with parameter environment ρ.  Free
-- variables are [local bit index, physical row ordinal, parameters].
-- The supplied rank prefix is the genuine old-language rank condition.
include P in
theorem literalSearchPack (q b R:A.α)(f:DFormula)(ρ:A.Env)(hρ:ρ 0=q)
    (hq:leP A (oneA A) q)
    (hR:RankLocal3229 A P q b R)
    (hDest:∀r,ltP A r (cnt A P q)→∃z,leP A z (A.succ q)∧
      ∀j,ltP A j b→(feval E (Arithmetic.push j (Arithmetic.push r ρ)) f↔
        (M).bit (A.add (A.mul z b) j) R))
    (hAct:∀r,ltP A r (cnt A P q)→∀j,ltP A j (num M 6)→
      ¬(feval E (Arithmetic.push (actionLocal A P b j) (Arithmetic.push r ρ)) f∧
        feval E (Arithmetic.push (A.succ (actionLocal A P b j)) (Arithmetic.push r ρ)) f)):
    ∃W:A.α, Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then W else R) (staticFormula .search)∧
      (M).length W=A.succ (area A P q b)∧
      (∀r j,ltP A r (cnt A P q)→ltP A j (stride A P b)→
        ((M).bit (addr A P q b r j) W↔feval E (Arithmetic.push j (Arithmetic.push r ρ)) f)):=by
  obtain ⟨W,hlen,hhead,hrows⟩:=markedRowGrid2965 A P f searchHeadD (A.succ q) (cnt A P q) (stride A P b) ρ
  have hmark:(M).bit (area A P q b) W:=actual_last_bit A P W (area A P q b) hlen
  have hpre:∀j,ltP A j q→(M).bit j W:=by
    intro j hj
    exact (hhead j (lt_trans A C _ _ _ hj (lt_self_succ A C q))).mpr
      ((searchHeadExact A P q j ρ hρ).mpr ((strictPA3085 A P _ _).mpr hj).2)
  have hzero:¬(M).bit q W:=by
    intro hh
    exact ((searchHeadExact A P q q ρ hρ).mp ((hhead q (lt_self_succ A C q)).mp hh)) rfl
  refine ⟨W,⟨?_,?_⟩,hlen,hrows⟩
  · change Eval M _ _ (renameSformula (fun _=>1) rankFormula)
    rw [renameSformula_eval]
    exact (rankExact3229 A P q b R).mpr hR
  · change Eval M _ _ (fullCodeFormula .search)
    refine ⟨hq,?_,?_,?_,hzero,?_,?_⟩
    · change (M).length W=A.add (A.add (A.add q (oneA A))
        (A.mul (A.mul q (num M 36)) (A.add b (num M 12)))) (oneA A)
      rw [add_one A C,add_one A C]
      exact hlen
    · change (M).bit (A.add (A.add q (oneA A)) (A.mul (A.mul q (num M 36)) (A.add b (num M 12)))) W
      rw [add_one A C];exact hmark
    · intro j hj hne
      change leP A j q ∧ j≠q at hne
      exact hpre j ((strictPA3085 A P _ _).mp hne)
    · simp [fullCodeFormula,Eval,evalTerm,all,existsN,free,len,le,lt,bit,
        PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,evalNumeral,push,
        fields,tapes,scans,←iff_iff_implies_and_implies,add_assoc A C]
      intro r hr hne
      have hr':ltP A r (cnt A P q):=(strictPA3085 A P _ _).mp ⟨hr,hne⟩
      obtain ⟨z,hz,hbits⟩:=hDest r hr'
      refine ⟨z,?_ ,?_⟩
      · change leP A z (A.add q (oneA A));rwa [add_one A C]
      · intro j hj hjne
        have hj':ltP A j b:=(strictPA3085 A P _ _).mp ⟨hj,hjne⟩
        have hh:((M).bit (addr A P q b r j) W↔(M).bit (A.add (A.mul z b) j) R):=
          (hrows r j hr' (destFit A P b j hj')).trans (hbits j hj')
        unfold addr rowAddr2965 at hh
        rw [add_assoc A C,←add_one A C] at hh
        exact hh
    · simp [fullCodeFormula,Eval,evalTerm,all,existsN,free,len,le,lt,bit,
        PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,evalNumeral,push,
        fields,tapes,scans,←iff_iff_implies_and_implies,add_assoc A C]
      intro r hr hrne j hj hjne hlo hhi
      have hr':ltP A r (cnt A P q):=(strictPA3085 A P _ _).mp ⟨hr,hrne⟩
      have hj':ltP A j (num M 6):=(strictPA3085 A P _ _).mp ⟨hj,hjne⟩
      have hfit:=actionFit A P b j hj'
      apply hAct r hr' j hj'
      refine ⟨(hrows r _ hr' hfit.1).mp ?_,(hrows r _ hr' hfit.2).mp ?_⟩
      · unfold rowAddr2965 actionLocal stride
        rw [add_assoc A C,←add_one A C];exact hlo
      · unfold rowAddr2965 actionLocal stride
        rw [add_assoc A C,←add_one A C q]
        change (M).bit (A.add (A.add (A.add q (oneA A))
          (A.add (A.mul r (A.add b (num M 12))) (A.add b (A.mul (num M 2) j)))) (oneA A)) W at hhi
        rw [add_assoc A C (A.add q (oneA A)),add_assoc A C (A.mul r (A.add b (num M 12))),
          add_one A C] at hhi
        simpa only [add_one A C] using hhi

#print axioms searchHeadExact
#print axioms destFit
#print axioms actionFit
#print axioms literalSearchPack
end ATG.PAResearch.A3353
