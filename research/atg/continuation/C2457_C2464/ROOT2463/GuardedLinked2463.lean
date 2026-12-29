import NativeData2463

/-! Exact final case split for BRCP linked solver. Uses the canonical
first successful fixed stage on a large set and separately handles an
actual malformed parse from the same program. It never asserts the
remaining stage-body implementation or its marked-field truth proof. -/
namespace ATG.PaperII.BatchPhysical2451
open ATG.AdviceNative2431
open BatchModel (Raw Row Unbounded)
open Filter
open PaperI.Native
open PNP.TM (TM)
open PCMEnum (Routine)
open ATG.PaperII.BatchPrefixRuntime (full)
noncomputable section
set_option maxHeartbeats 1800000

def LegalQuery (F:Seq)(m:Nat):Prop:=
  (RawParser.parse (F m).bits).isSome=true

def FixedCoverage (r:Routine)(U:Ultrafilter Nat):Prop:=
  ∀ F:Seq,represented U F → (∀ᶠ m in (U:Filter Nat),LegalQuery F m) →
  ∃ i j,∀ᶠ m in (U:Filter Nat),∃ raw row,
    (F m).bits=mark raw ∧ guardStage r m raw (i,j)=some row

/-- Exact local fixed-index verdict obligation, with the actual raw
query, stage and represented SAT predicate. -/
def FixedStageTruth (r:Routine)(U:Ultrafilter Nat):Prop:=
  ∀ F:SR U,∀ k l (v:Bool),
    (∀ᶠ m in (U:Filter Nat),LegalQuery F.val m) →
    (∀ᶠ m in (U:Filter Nat),∃ row,
      guardedRuntime r m (rawOf (F.val m)) (schedule m)=some ((k,l),row) ∧
      guardStage r m (rawOf (F.val m)) (k,l)=some row ∧ row.bit=v) →
    (v=true↔satCoords F)

/-- Fixed finite physical stage overhead is enough. There is no global P
claim about the linked solver as a function of all stage descriptors. -/
def LocalExec {s:Nat}(body:TM s)(r:Routine):Prop:=
  ∀ i j:Nat,∃ d M:Nat,∀ m (raw:Raw) row,
    M≤m → (RawParser.parse (mark raw)).isSome=true →
      guardStage r m raw (i,j)=some row →
    ∃ (v:Pair×BatchModel.Row) (k:Nat),
      guardedRuntime r m raw (schedule m)=some v ∧
      k≤((full (List.replicate m true) raw).length+2)^d ∧
      (PNP.TM.steps (linked body)
          (PNP.TM.initConfig (linked body) (full (List.replicate m true) raw)) k).state=.halted (verdict v.2.bit)

def BadExec {s:Nat}(body:TM s):Prop:=
  ∃ d M:Nat,∀ m (raw:Raw),M≤m →
    (RawParser.parse (mark raw)).isSome=false →
    ∃ k,k≤((full (List.replicate m true) raw).length+2)^d ∧
      (PNP.TM.steps (linked body)
          (PNP.TM.initConfig (linked body) (full (List.replicate m true) raw)) k).state=.halted .reject

theorem not_sat_of_malformed (U:Ultrafilter Nat)(F:SR U)
    (hbad:∀ᶠ m in (U:Filter Nat),(RawParser.parse (F.val m).bits).isSome=false):
    ¬satCoords F :=by
  rintro ⟨A,hA⟩
  have hh:∀ᶠ m in (U:Filter Nat),False:=by
    apply (hbad.and hA).mono
    intro m hm
    obtain ⟨h1,h2⟩:=hm
    cases h:RawParser.parse (F.val m).bits <;> simp_all [RawParser.verify]
  exact (PCMFiniteModel.asLarge U).proper hh

theorem linkedSound_of_stages {s:Nat}(body:TM s)(r:Routine)(U:Ultrafilter Nat)
    (hu:Unbounded (PCMFiniteModel.asLarge U))
    (cov:FixedCoverage r U)(truth:FixedStageTruth r U)
    (run:LocalExec body r)(bad:BadExec body):LinkedSound body U:=by
  intro F hn
  let V:=PCMFiniteModel.asLarge U
  have hsplit:V.mem (fun m=>LegalQuery F.val m ∨ (RawParser.parse (F.val m).bits).isSome=false):=by
    apply Filter.Eventually.of_forall
    intro m
    unfold LegalQuery
    cases (RawParser.parse (F.val m).bits).isSome <;> simp
  rcases V.split hsplit with hlegal|hbad
  · obtain ⟨i,j,hc⟩:=cov F.val F.property hlegal
    obtain ⟨k,l,v,hstage⟩:=fixed_guarded_verdict r U hu F.val i j hc
    obtain ⟨d,M,hrun⟩:=run k l
    have htail:∀ᶠ m in (U:Filter Nat),M≤m:=hu M
    refine ⟨v,d,?_,truth F k l v hlegal hstage⟩
    have hl:∀ᶠ m in (U:Filter Nat),LegalQuery F.val m:=hlegal
    apply (htail.and (hn.and (hl.and hstage))).mono
    intro m hm
    obtain ⟨row,hg,hg',hb⟩:=hm.2.2.2
    have hleg:(RawParser.parse (mark (rawOf (F.val m)))).isSome=true:=by
      rw [rawOf_mark _ hm.2.1]
      exact hm.2.2.1
    obtain ⟨p,t,hp,ht,hstate⟩:=hrun m (rawOf (F.val m)) row hm.1 hleg hg'
    rw [hg] at hp
    have he:((k,l),row)=p:=Option.some.inj hp
    subst p
    exact ⟨t,ht,by simpa [hb] using hstate⟩
  · obtain ⟨d,M,hrun⟩:=bad
    have htail:∀ᶠ m in (U:Filter Nat),M≤m:=hu M
    refine ⟨false,d,?_,?_⟩
    · have hb:∀ᶠ m in (U:Filter Nat),(RawParser.parse (F.val m).bits).isSome=false:=hbad
      apply (htail.and (hn.and hb)).mono
      intro m hm
      have hbad':(RawParser.parse (mark (rawOf (F.val m)))).isSome=false:=by
        rw [rawOf_mark _ hm.2.1]
        exact hm.2.2
      obtain ⟨k,hk,hstate⟩:=hrun m (rawOf (F.val m)) hm.1 hbad'
      exact ⟨k,hk,hstate⟩
    · exact ⟨fun h=>Bool.false_ne_true h |>.elim,fun h=>(not_sat_of_malformed U F hbad h).elim⟩

#print axioms not_sat_of_malformed
#print axioms linkedSound_of_stages
end
end ATG.PaperII.BatchPhysical2451
