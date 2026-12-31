import CodeRows3229
namespace ATG.PAResearch.L3229
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
def Static3229(q b e R:A.α):Prop:=
  Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)
include P in
theorem header3229(q b e R:A.α)(h:Static3229 A P q b e R):
    (∀j,ltP A j q→(M).bit j e)∧¬(M).bit q e:=by
  have hh:=h.2.2.2.2
  change ((∀j,leP A j q→(leP A j q∧j≠q)→(M).bit j e)∧¬(M).bit q e∧_) at hh
  exact ⟨fun j hj=>hh.1 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj),hh.2.1⟩
include P in
theorem headerStateUnique3229(q b q' b' e R R':A.α)
    (h:Static3229 A P q b e R)(h':Static3229 A P q' b' e R'):q=q':=by
  by_contra hne
  rcases le_total A C q q' with he|he
  · exact (header3229 A P q b e R h).2 ((header3229 A P q' b' e R' h').1 q
      ((strictPA3085 A P _ _).mp ⟨he,hne⟩))
  · exact (header3229 A P q' b' e R' h').2 ((header3229 A P q b e R h).1 q'
      ((strictPA3085 A P _ _).mp ⟨he,Ne.symm hne⟩))
include P in
theorem headerWidthUnique3229(q b q' b' e R R':A.α)
    (h:Static3229 A P q b e R)(h':Static3229 A P q' b' e R'):q=q'∧b=b':=by
  have eq:=headerStateUnique3229 A P q b q' b' e R R' h h'
  subst q'
  obtain ⟨hq,hl⟩:=actual_static_dimensions A P q b e R h
  obtain ⟨_,hl'⟩:=actual_static_dimensions A P q b' e R' h'
  refine ⟨rfl,?_⟩
  have hh:=hl.symm.trans hl'
  unfold codeSize at hh
  have he:=add_cancel_left A C _ _ _ ((C).inj _ _ hh)
  have hpos:ltP A A.zero (A.mul q (ATG.PAResearch.L2581.num A P (scans .decision))):=by
    have hm:=mul_mono₂ A P _ _ _ _ hq (num_positive A P _ (by decide : 0<scans .decision))
    change leP A (A.mul (oneA A) (oneA A)) _ at hm
    rw [one_mul A C] at hm
    exact lt_le_trans A C _ _ _ (succ_pos A C A.zero) hm
  let m:=A.mul q (ATG.PAResearch.L2581.num A P (scans .decision))
  let c:=ATG.PAResearch.L2581.num A P (2*fields .decision)
  change A.mul m (A.add b c)=A.mul m (A.add b' c) at he
  have hm:ltP A A.zero m:=hpos
  by_contra hn
  rcases le_total A C b b' with hb|hb
  · have hlt:ltP A (A.add b c) (A.add b' c):=by
      rw [add_comm A C b c,add_comm A C b' c]
      exact add_lt_mono_left A C _ _ _ ((strictPA3085 A P _ _).mp ⟨hb,hn⟩)
    have hmul:=mul_lt_mono_left A C _ _ m hm hlt
    exact (ATG.PAResearch.L2525.lt_irrefl A C _) (he ▸ hmul)
  · have hlt:ltP A (A.add b' c) (A.add b c):=by
      rw [add_comm A C b' c,add_comm A C b c]
      exact add_lt_mono_left A C _ _ _ ((strictPA3085 A P _ _).mp ⟨hb,Ne.symm hn⟩)
    have hmul:=mul_lt_mono_left A C _ _ m hm hlt
    exact (ATG.PAResearch.L2525.lt_irrefl A C _) (he ▸ hmul)
#print axioms header3229
#print axioms headerStateUnique3229
#print axioms headerWidthUnique3229
end ATG.PAResearch.L3229
