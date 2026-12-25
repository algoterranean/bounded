import PaperIIICantorBooleanCoding

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms ATGPaperIIIActualMixedCut
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def candidateFractions (n:Nat) : List FractionCode :=
  (1,1)::(booleanData limitBox n).1

theorem candidateFractions_prim : Primrec candidateFractions :=
  Primrec.list_cons.comp (Primrec.const _) (Primrec.fst.comp (booleanData_prim.comp (Primrec.const limitBox) Primrec.id))

theorem candidateFractions_valid (n:Nat) (a:FractionCode) (ha:a∈candidateFractions n) :
    0<a.1 ∧ a.1≤a.2 := by
  rcases List.mem_cons.mp ha with h|h
  · subst a
    decide
  · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp h
    exact ⟨z.2.pos,z.2.proper.le⟩

theorem candidateFractions_den (n:Nat) (a:FractionCode) (ha:a∈candidateFractions n) : 0<a.2 :=
  (candidateFractions_valid n a ha).1.trans_le (candidateFractions_valid n a ha).2

theorem candidateFractions_axis (n:Nat) (i:Bool) (x:ℝ)
    (hx:x∈(decodeBoolean n).axisCandidates i) :
    ∃ a∈candidateFractions n,rate a.1 a.2=x := by
  classical
  unfold BooleanProbeExpr.axisCandidates at hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ⟨(1,1),List.mem_cons_self,by norm_num [rate]⟩
  · obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    have hm:=((decodeBoolean n).mem_axisAtoms i z).mp hz
    exact ⟨fracOf z,List.mem_cons_of_mem _ (List.mem_map_of_mem hm),rfl⟩

/-- All potential threshold values are finite written fractions plus 1.
We may check the same larger grid on both axes: every extra grid
valuation is admissible when its thresholds dominate the point. -/
def booleanGridPredicate (r:BoxCode) (n:Nat) : Prop :=
  ∀ a∈candidateFractions n,∀ b∈candidateFractions n,
    numericLE r.1 a=true → numericLE r.2 b=true → (booleanData (a,b) n).2=true

theorem booleanGridPredicate_prim : PrimrecPred (fun x:BoxCode×Nat=>booleanGridPredicate x.1 x.2) := by
  let U := BoxCode×Nat
  let V := FractionCode×U
  let W := FractionCode×V
  have ha:Primrec (fun x:W=>x.2.1):=Primrec.fst.comp Primrec.snd
  have hb:Primrec (fun x:W=>x.1):=Primrec.fst
  have hr:Primrec (fun x:W=>x.2.2.1):=Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hn:Primrec (fun x:W=>x.2.2.2):=Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hA:=Primrec.eq.comp (numericLE_prim.comp (Primrec.fst.comp hr) ha) (Primrec.const true)
  have hB:=Primrec.eq.comp (numericLE_prim.comp (Primrec.snd.comp hr) hb) (Primrec.const true)
  have hE:=Primrec.eq.comp (Primrec.snd.comp (booleanData_prim.comp (ha.pair hb) hn)) (Primrec.const true)
  have hP : PrimrecRel (fun (b:FractionCode) (v:V)=>
      numericLE v.2.1.1 v.1=true → numericLE v.2.1.2 b=true →
      (booleanData (v.1,b) v.2.2).2=true) :=
    (hA.not.or (hB.not.or hE)).of_eq (fun x=>by
      classical
      constructor
      · rintro (h|h|h) h₁ h₂
        · exact (h h₁).elim
        · exact (h h₂).elim
        · exact h
      · intro h
        by_cases h₁:numericLE x.2.2.1.1 x.2.1=true
        · by_cases h₂:numericLE x.2.2.1.2 x.1=true
          · exact Or.inr (Or.inr (h h₁ h₂))
          · exact Or.inr (Or.inl h₂)
        · exact Or.inl h₁)
  have hAll : PrimrecRel (fun (a:FractionCode) (u:U)=>
      ∀ b∈candidateFractions u.2, numericLE u.1.1 a=true → numericLE u.1.2 b=true →
      (booleanData (a,b) u.2).2=true) :=
    hP.forall_mem_list.comp (candidateFractions_prim.comp (Primrec.snd.comp Primrec.snd)) Primrec.id
  exact hAll.forall_mem_list.comp (candidateFractions_prim.comp Primrec.snd) Primrec.id

def booleanGridTest (r:BoxCode) (n:Nat) : Bool :=
  ((candidateFractions n).all fun a=>(candidateFractions n).all fun b=>
    !numericLE r.1 a || !numericLE r.2 b || (booleanData (a,b) n).2)

theorem booleanGridTest_iff (r:BoxCode) (n:Nat) :
    booleanGridTest r n=true ↔ booleanGridPredicate r n := by
  unfold booleanGridTest booleanGridPredicate
  simp only [List.all_eq_true, Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro h a ha b hb hA hB
    have h':=h a ha b hb
    simp [hA,hB] at h'
    exact h'
  · intro h a ha b hb
    cases hA:numericLE r.1 a <;> cases hB:numericLE r.2 b <;> simp [hA,hB]
    exact h a ha b hb hA hB

theorem booleanGridTest_prim : Primrec₂ booleanGridTest := by
  classical
  exact booleanGridPredicate_prim.decide.of_eq (fun x=>by
    apply Bool.eq_iff_iff.mpr
    simpa using (booleanGridTest_iff x.1 x.2).symm)

theorem rationalPoint_proper_of_valid (r:BoxCode) (hr:validBox r) :
    properPoint (rationalPoint r) := by
  obtain ⟨ha,had,hb,hbd⟩:=hr
  unfold properPoint rationalPoint boxX boxY rate
  dsimp
  have hda:0<r.1.2:=ha.trans_le had
  have hdb:0<r.2.2:=hb.trans_le hbd
  refine ⟨div_pos (by exact_mod_cast ha) (by exact_mod_cast hda),
    div_pos (by exact_mod_cast hb) (by exact_mod_cast hdb),?_ ,?_⟩
  · exact (div_le_one (by exact_mod_cast hda)).mpr (by exact_mod_cast had)
  · exact (div_le_one (by exact_mod_cast hdb)).mpr (by exact_mod_cast hbd)

theorem booleanGridTest_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (r:BoxCode) (hr:validBox r) (n:Nat) :
    booleanGridTest r n=true ↔ mixedPointTheory p q (rationalPoint r) ((decodeBoolean n).formula p q) := by
  have hd₁:0<r.1.2:=hr.1.trans_le hr.2.1
  have hd₂:0<r.2.2:=hr.2.2.1.trans_le hr.2.2.2
  have hp:=rationalPoint_proper_of_valid r hr
  rw [booleanGridTest_iff,cantorPoint_boolean_exact p q hpq _ hp]
  change booleanGridPredicate r n ↔ ∀ v, (decodeBoolean n).compatible (boxX r) (boxY r) v → _
  constructor
  · intro h v hv
    let e:=decodeBoolean n
    obtain ⟨S,hSm,hS,hS1,hSv⟩:=e.axis_threshold v false hp.2.2.1 hv.1
    obtain ⟨T,hTm,hT,hT1,hTv⟩:=e.axis_threshold v true hp.2.2.2 hv.2
    obtain ⟨a,ha,haR⟩:=candidateFractions_axis n false S hSm
    obtain ⟨b,hb,hbR⟩:=candidateFractions_axis n true T hTm
    have hva:=candidateFractions_valid n a ha
    have hvb:=candidateFractions_valid n b hb
    have h1 : numericLE r.1 a=true := (numericLE_exact _ _ hd₁ (candidateFractions_den n a ha)).mpr
      (by rw [haR]; exact hS)
    have h2 : numericLE r.2 b=true := (numericLE_exact _ _ hd₂ (candidateFractions_den n b hb)).mpr
      (by rw [hbR]; exact hT)
    have hEval:boolEval (a,b) e=true:=h a ha b hb h1 h2
    have he := (boolEval_exact (a,b) ⟨hva.1,hva.2,hvb.1,hvb.2⟩ e).mp hEval
    have he' : e.eval (sideAdmitted S T) := by
      change e.eval (sideAdmitted (rate a.1 a.2) (rate b.1 b.2)) at he
      rwa [haR,hbR] at he
    apply (e.eval_congr_support v (sideAdmitted S T) ?_).mpr he'
    rintro ⟨i,z⟩ hz
    cases i
    · exact hSv z ((e.mem_axisAtoms false z).mpr hz)
    · exact hTv z ((e.mem_axisAtoms true z).mpr hz)
  · intro H a ha b hb hA hB
    have hva:=candidateFractions_valid n a ha
    have hvb:=candidateFractions_valid n b hb
    have hs : boxX r≤boxX (a,b) := (numericLE_exact _ _ hd₁ (candidateFractions_den n a ha)).mp hA
    have ht : boxY r≤boxY (a,b) := (numericLE_exact _ _ hd₂ (candidateFractions_den n b hb)).mp hB
    have he := H _ ((decodeBoolean n).threshold_compatible hs ht)
    exact (boolEval_exact (a,b) ⟨hva.1,hva.2,hvb.1,hvb.2⟩ (decodeBoolean n)).mpr he

#print axioms candidateFractions_prim
#print axioms candidateFractions_valid
#print axioms candidateFractions_den
#print axioms candidateFractions_axis
#print axioms booleanGridPredicate_prim
#print axioms booleanGridTest_iff
#print axioms booleanGridTest_prim
#print axioms rationalPoint_proper_of_valid
#print axioms booleanGridTest_exact
end
end ATG.GuardedResourcePrograms
