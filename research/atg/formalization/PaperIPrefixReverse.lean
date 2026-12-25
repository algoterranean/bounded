import PaperIPrefixPopulate
/-! Reverse physical CNF rows to actual trace checker in V0 models. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PaperI.PrefixReverse
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixBudget
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical

section Reverse
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem slot_widthI (B : M.Num) : M.add B (nv M 2)=suc M (suc M B) := by
  rw [suc,suc,add_assoc F H s,←nv_one F H s,nv_add F]

theorem active_node_fieldI (W B D L y j k x c t : M.Num) (d : Nat) (e : Tree M)
    (hw : MWell W B d e) (hk : M.le k (nv M 5)) (hx : M.le x D) (hc : M.le c D) (ht : M.le t D)
    (hs : mspec d (mparam M W B W y k x c t) e) :
    ∀ f v,NodeFieldI M W B D L y j f v d e↔MRecField M L f v (gateRecordI M y k x c t j) := by
  intro f v
  constructor
  · rintro (⟨k',hk',x',hx',c',hc',t',ht',hs',hf⟩|⟨hn,hf⟩)
    · obtain ⟨rfl,rfl,rfl,rfl⟩:=mspec_unique F H s W B W y k x c t k' x' c' t' d e hw hs hs'
      exact hf
    · exact False.elim (hn ⟨k,hk,x,hx,c,hc,t,ht,hs⟩)
  · intro hf;exact Or.inl ⟨k,hk,x,hx,c,hc,t,ht,hs,hf⟩

theorem active_row_fieldI (W B D L off j k x c t : M.Num) (d : Nat) (e : Tree M)
    (hw : MWell W B d e) (ho : strict M off (mspan M B d)) (hj : strict M j (M.add B (nv M 2)))
    (hk : M.le k (nv M 5)) (hx : M.le x D) (hc : M.le c D) (ht : M.le t D)
    (hs : mspec d (mparam M W B W (M.add W off) k x c t) e) :
    let row:=M.add (M.mul off (M.add B (nv M 2))) j
    ∀ f v,RowFieldI M W B D L row f v d e↔MRecField M L f v (gateRecordI M (M.add W off) k x c t j) := by
  dsimp only
  let row:=M.add (M.mul off (M.add B (nv M 2))) j
  have hj': M.le j (suc M B):=(F.B11 _ _).mpr (slot_widthI F H s B ▸ hj)
  have hrow:=row_index_realI F H s B off j d ho hj'
  have hn:=active_node_fieldI F H s W B D L (M.add W off) j k x c t d e hw hk hx hc ht hs
  intro f v
  constructor
  · rintro (⟨off',ho',j',hj',he,hf⟩|⟨he,hf⟩|⟨he,hf⟩)
    · obtain ⟨rfl,rfl⟩:=rect_unique_general F H s off off' j j' (M.add B (nv M 2)) hj
        (by rw [slot_widthI F H s B];exact (F.B11 _ _).mp hj') he
      exact (hn f v).mp hf
    · exact False.elim (hrow.2 he)
    · exact False.elim ((strict_le_trans F H s _ _ _ hrow (le_suc F _ _ (le_refl F _))).2 he)
  · intro hf;exact Or.inl ⟨off,ho,j,hj',rfl,(hn f v).mpr hf⟩

theorem root_row_fieldI (W B D L : M.Num) (d : Nat) (e : Tree M) :
    ∀ f v,RowFieldI M W B D L (realRowsI M B d) f v d e↔MRecField M L f v (unitI M (M.add W (nv M 2)) M.one) := by
  intro f v
  constructor
  · rintro (⟨off,ho,j,hj,he,hf⟩|⟨_,hf⟩|⟨he,hf⟩)
    · exact False.elim ((row_index_realI F H s B off j d ho hj).2 he.symm)
    · exact hf
    · exact False.elim (((F.B11 _ _).mp (le_refl F _)).2 he)
  · intro hf;exact Or.inr (Or.inl ⟨rfl,hf⟩)

theorem root_row_insideI (B : M.Num) (d : Nat) : strict M (realRowsI M B d) (rowsI M B d) := by
  have hh:=add_strict_left F H s M.zero (nv M 2) (realRowsI M B d) (nv_strict F 0 2 (by decide))
  simpa [rowsI,F.B3] using hh

theorem row_lt_totalI (B row : M.Num) (d : Nat) (hr : strict M row (realRowsI M B d)) :
    strict M row (rowsI M B d) :=
  strict_le_trans F H s _ _ _ hr (F.B8 _ _)

/-- For any actual byte row whose descriptor is known, its physical literal
hit is equivalent to the directly specified record, not merely an
existentially selected record. -/
theorem physical_known_recordI (W B row : M.Num) (d : Nat) (e : Tree M) (Z V A : M.Str)
    (hw : MWell W B d e)
    (hr : strict M row (rowsI M B d))
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z)
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
       (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z))
    (h0 : ¬M.bit M.zero A) (h1 : ¬M.bit M.one A)
    (r : MRec M) (hsmall : RecSmall M (commonU M W B d) r)
    (hrecord : ∀ f v,RowFieldI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) row f v d e↔
      MRecField M (commonLen M (commonU M W B d)) f v r) :
    RawHitI M (PhysicalRowCode M V (commonLen M (commonU M W B d)) row) (fun i=>M.bit i A)↔
      MRecSat M (fun i=>M.bit i A) r := by
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  obtain ⟨u,a,b,ha⟩:=recordArithmetic_total F H s L r.hn r.x r.step r.count (common_len_boundI F H s U r hsmall)
  have hcap:=common_field_boundsI F H s U r u a b hsmall (commonU_boundsI F H s W B d).2.2.2 ha
  have hrs : ∀ i v,i<8→(RowFieldI M W B D L row (nv M i) v d e↔v=fieldPick i r.hn r.hp r.x r.step r.count r.pol a b) :=
    fun i v hi=>(hrecord _ _).trans (recField_exactI F H s L r u a b v i hi ha)
  have htok:=rowToken_populatedI F H s W B D L row d e Z hz hr r a b hcap hrs
  exact physical_raw_clause_satI F H s D (rowsI M B d) L row Z V A r u a b
    (commonLen_posI F H s U) (all_rows_populatedI F H s W B d e Z hw hz) hbits hr ha hsmall.hp hsmall.pol htok h0 h1

theorem physical_rows_imply_slotsI (W B : M.Num) (d : Nat) (e : Tree M) (Z V A : M.Str)
    (hw : MWell W B d e)
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z)
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
       (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z))
    (h0 : ¬M.bit M.zero A) (h1 : ¬M.bit M.one A)
    (hrows : ∀ row,strict M row (rowsI M B d)→
      RawHitI M (PhysicalRowCode M V (commonLen M (commonU M W B d)) row) (fun i=>M.bit i A)) :
    MSlotsCheck M W B W d e (fun i=>M.bit i A)∧M.bit (M.add W (nv M 2)) A := by
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  obtain ⟨hP,hP',hB,h8⟩:=commonU_boundsI F H s W B d
  have hU: M.le U D := (commonD_boundsI F H s U).2.2
  have hone : M.le M.one U := by
    apply le_trans F H s _ _ _ _ h8;rw [←nv_one F H s];exact nv_le F 1 8 (by decide)
  constructor
  · intro y k x c t hg j hj
    obtain ⟨hlo,hhi⟩:=mspec_interval F H s d (mparam M W B W y k x c t) e hw hg
    obtain ⟨off,he⟩:=(le_difference F H s W y).mp hlo
    have ho : strict M off (mspan M B d) := by
      apply strict_cancel_add_left F H s W _ _
      rw [he];exact hhi
    have hj' : M.le j (suc M B) := by rw [slot_widthI F H s B] at hj;exact (F.B11 _ _).mpr hj
    let row:=M.add (M.mul off (M.add B (nv M 2))) j
    have hr:=row_lt_totalI F H s B row d (row_index_realI F H s B off j d ho hj')
    rw [←he] at hg ⊢
    obtain ⟨hk,hx,hc,ht⟩:=common_gate_allI F H s W B (M.add W off) k x c t d e hw hg
    have hsmall:=gate_smallI F H s U (M.add W off) k x c t j
      (le_trans F H s _ _ _ (add_le_add_left F H s _ _ W ho.1) hP) hx hc ht (le_trans F H s _ _ _ hj' hB) hone
    have hf:=active_row_fieldI F H s W B D L off j k x c t d e hw ho hj hk
      (le_trans F H s _ _ _ hx hU) (le_trans F H s _ _ _ hc hU) (le_trans F H s _ _ _ ht hU) hg
    exact (physical_known_recordI F H s W B row d e Z V A hw hr hz hbits h0 h1 _ hsmall hf).mp (hrows row hr)
  · let r:=unitI M (M.add W (nv M 2)) M.one
    have hsmall:=unit_smallI F H s U (M.add W (nv M 2)) M.one
      (le_trans F H s _ _ _ (add_le_add_right F H s _ _ _ (le_trans F H s _ _ _ (F.B8 _ _) hP)) (F.B8 _ _)) (Or.inr rfl)
    have hr:=root_row_insideI F H s B d
    have hf:=root_row_fieldI F H s W B D L d e
    have hs: MRecSat M (fun i=>M.bit i A) r:=(physical_known_recordI F H s W B _ d e Z V A hw hr hz hbits h0 h1 _ hsmall hf).mp (hrows _ hr)
    exact (unitISat F _ _ _).mp hs |>.mpr rfl

/-- Evaluation with the unknown trace supplied by arbitrary bit values
and a declared model-number length. Quantifiers retain their actual bounds. -/
def VirtualEval (M : Model) (ν : NEnv M) (W : M.Num) (s : SEnv M) (a : M.Num→Prop) : Formula→Prop
  | .falsum=>False
  | .truth=>True
  | .eq t u=>mterm M ν W s t=mterm M ν W s u
  | .le t u=>M.le (mterm M ν W s t) (mterm M ν W s u)
  | .strEq _ _=>False
  | .bit t j=>if j=1 then strict M (mterm M ν W s t) W∧a (mterm M ν W s t) else M.bit (mterm M ν W s t) (s j)
  | .not p=>¬VirtualEval M ν W s a p
  | .and p q=>VirtualEval M ν W s a p∧VirtualEval M ν W s a q
  | .or p q=>VirtualEval M ν W s a p∨VirtualEval M ν W s a q
  | .implies p q=>VirtualEval M ν W s a p→VirtualEval M ν W s a q
  | .allLE t p=>∀ i,M.le i (mterm M ν W s t)→VirtualEval M (push i ν) W s a p
  | .someLE t p=>∃ i,M.le i (mterm M ν W s t)∧VirtualEval M (push i ν) W s a p

theorem expandM_virtualI (ν : NEnv M) (W : M.Num) (a : M.Num→Prop) (p : Formula) :
    (expandM M ν W s p).eval a↔VirtualEval M ν W s a p := by
  induction p generalizing ν with
  | falsum|truth|eq|le|strEq=>rfl
  | bit t i=>
    simp only [expandM,VirtualEval]
    by_cases hi : i=1
    · subst i;simp only [if_true]
      by_cases h : strict M (mterm M ν W s t) W <;> simp [h,Tree.eval]
    · simp [hi,Tree.eval]
  | not p ih=>simp only [expandM,Tree.eval,VirtualEval,ih]
  | and p q ih ih'=>simp only [expandM,tree_conj_eval F H s,VirtualEval,ih,ih']
  | or p q ih ih'=>simp only [expandM,tree_disj_eval F H s,VirtualEval,ih,ih']
  | implies p q ih ih'=>
    simp only [expandM,tree_disj_eval F H s,Tree.eval,VirtualEval,ih,ih']
    exact ⟨fun h hp=>h.elim (fun hn=>False.elim (hn hp)) id,
      fun h=>by by_cases hp : VirtualEval M ν W s a p;exact Or.inr (h hp);exact Or.inl hp⟩
  | allLE t p ih=>simp only [expandM,Tree.eval,VirtualEval,←F.B11,ih]
  | someLE t p ih=>simp only [expandM,Tree.eval,VirtualEval,←F.B11,ih]

/-- Extract the *actual* terminal-marker constraint from the native
dynamic body before there is a represented trace string. -/
theorem native_virtual_markerI (k : PaperI.Native.Kind) (ν : NEnv M)
    (W : M.Num) (a : M.Num→Prop)
    (h : VirtualEval M ν W s a (PaperI.RankFormula.validNativeTraceFormula k)) :
    ∃ marker,suc M marker=W∧a marker := by
  let area := PaperI.NativeFormula.add PaperI.RankFormula.dynRankSize (PaperI.NativeFormula.mul
    (PaperI.NativeFormula.succ PaperI.RankFormula.dynT) (PaperI.RankFormula.dynRowSize k))
  let m:=mterm M ν W s (area 0)
  have hh : VirtualEval M ν W s a (PaperI.RankFormula.dynamicBodyFormula k) := h.2
  change _ ∧ _ ∧ (W=suc M m)∧(strict M m W∧a m)∧_ at hh
  exact ⟨m,hh.2.2.1.symm,hh.2.2.2.1.2⟩

/-- Projection by bare bounded comprehension reads the shifted input bits
without forcing or changing a single bit. Its last bit is proved true. -/
theorem shifted_trace_projectionI (A : M.Str) (W marker : M.Num) (hm : suc M marker=W)
    (hb : M.bit (M.add marker (nv M 2)) A) :
    ∃ T : M.Str,M.length T=W∧
      ∀ j,strict M j W→(M.bit j T↔M.bit (M.add j (nv M 2)) A) := by
  let p : Formula:=.bit (.add (.var 0) (C 2)) 0
  let n : NEnv M:=fun _=>W
  let σ : SEnv M:=fun _=>A
  obtain ⟨T,hl,hbit⟩:=(V0.comp_semantics M p (.var 1) n σ).mp (H _ (V0.Axiom.compOf (.var 1) p) n σ)
  change M.le (M.length T) W at hl
  have hbits : ∀ j,strict M j W→(M.bit j T↔M.bit (M.add j (nv M 2)) A) := by
    intro j hj
    exact (hbit j hj).trans (by simp [p,Eval,evalTerm,push,mval_C,σ])
  have hmarker : strict M marker W := by rw [←hm];exact (F.B11 _ _).mp (le_refl F _)
  have hbT: M.bit marker T := (hbits marker hmarker).mpr hb
  have hlen := suc_le_of_strict F _ _ (F.L1 _ _ hbT)
  rw [hm] at hlen
  exact ⟨T,F.B7 _ _ hl hlen,hbits⟩

/-- Every actual raw-row satisfying assignment of the represented native
CNF yields a real marked trace, with its original marker (no forced bit). -/
theorem native_rows_reverseI (k : PaperI.Native.Kind) (ν : NEnv M) (W B : M.Num)
    (Z V A : M.Str)
    (hw : MWell W B (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k))
       (expandM M ν W s (PaperI.RankFormula.validNativeTraceFormula k)))
    (hz : let p:=PaperI.RankFormula.validNativeTraceFormula k; let d:=formulaDepth p
      PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W s p) Z)
    (hbits : let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k); let U:=commonU M W B d
      ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M U)))→
       (M.bit j V↔MEmitBit M (commonD M U) (rowsI M B d) (commonLen M U) j Z))
    (h0 : ¬M.bit M.zero A) (h1 : ¬M.bit M.one A)
    (hrows : let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)
      ∀ row,strict M row (rowsI M B d)→
      RawHitI M (PhysicalRowCode M V (commonLen M (commonU M W B d)) row) (fun i=>M.bit i A)) :
    ∃ T : M.Str,M.length T=W ∧
      (∀ j,strict M j W→(M.bit j T↔M.bit (M.add j (nv M 2)) A)) ∧
      Eval M ν (replaceTrace M s T) (PaperI.RankFormula.validNativeTraceFormula k) := by
  let p:=PaperI.RankFormula.validNativeTraceFormula k
  let d:=formulaDepth p
  let e:=expandM M ν W s p
  let a:=fun i=>M.bit (M.add i (nv M 2)) A
  obtain ⟨hslots,hroot⟩:=physical_rows_imply_slotsI F H s W B d e Z V A hw hz hbits h0 h1 hrows
  have hg:= (slotsCheck_iff F H s W B W d e (fun i=>M.bit i A) hw h0).mp hslots
  have he : e.eval a := (mgateCheck_sound W B W d e a hw hg).mp hroot
  have hv : VirtualEval M ν W s a p := (expandM_virtualI F H s ν W a p).mp he
  obtain ⟨marker,hmarker,hb⟩:=native_virtual_markerI F H s k ν W a hv
  obtain ⟨T,hT,hTbits⟩:=shifted_trace_projectionI F H s A W marker hmarker hb
  refine ⟨T,hT,hTbits,?_⟩
  have he' : e.eval (fun i=>M.bit i T) :=
    (tree_eval_localI W B d e hw a _ (fun i hi=>(hTbits i hi).symm)).mp he
  change (expandM M ν W s p).eval (fun i=>M.bit i T) at he'
  rw [←hT] at he'
  exact (expandM_trace F H s ν T p (native_NoSE k)).mp he'

theorem lt_add_positiveI (x z : M.Num) (h : strict M M.zero z) : strict M x (M.add x z) := by
  simpa [F.B3] using add_strict_left F H s M.zero z x h

/-- Actual child references, not unused descriptor fields, lie strictly
inside the allocated gate/input interval, including nonstandard ranges. -/
theorem mspec_used_refsI (d : Nat) (g : MP M) (e : Tree M)
    (hw : MWell g.W g.B d e) (hb : M.le g.W g.base) (h : mspec d g e) :
    ((g.tag=nv M 2∨g.tag=nv M 3)→strict M g.arg (M.add g.base (mspan M g.B d)))∧
    ((g.tag=nv M 4∨g.tag=nv M 5)→∀ i,strict M i g.count→
      strict M (M.add g.arg (M.mul i g.stride)) (M.add g.base (mspan M g.B d))) := by
  have hW:=le_trans F H s g.W g.base (M.add g.base (mspan M g.B d)) hb (F.B8 _ _)
  induction d generalizing g e with
  | zero=>
    cases e with
    | atom i=>
      rcases h with ⟨_,hk,hx,_,_⟩
      rw [hk,hx]
      exact ⟨fun _=>strict_le_trans F H s _ _ _ hw hW,fun h=>False.elim (h.elim (nv_ne F 2 4 (by decide)) (nv_ne F 2 5 (by decide)))⟩
    | constant p=>
      rcases h with ⟨_,h⟩|⟨_,h⟩ <;> rcases h with ⟨_,hk,_,_,_⟩ <;> rw [hk] <;>
        simp [←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F]
    | not p|all c es|any c es=>exact False.elim hw
  | succ d ih=>
    have child : ∀ i,strict M i g.B→∀ e',MWell g.W g.B d e'→mspec d (g.child d i) e'→
      ((g.tag=nv M 2∨g.tag=nv M 3)→strict M g.arg (M.add g.base (mspan M g.B (d+1))) )∧
      ((g.tag=nv M 4∨g.tag=nv M 5)→∀ j,strict M j g.count→
        strict M (M.add g.arg (M.mul j g.stride)) (M.add g.base (mspan M g.B (d+1)))) := by
      intro i hi e' hwell hs
      have hb' : M.le g.W (g.child d i).base := le_trans F H s _ _ _ hb (child_loI F H s _ _ _ _).1
      obtain ⟨ha,ht⟩:=ih (g.child d i) e' hwell hb' hs (le_trans F H s _ _ _ hb' (F.B8 _ _))
      exact ⟨fun hk=>strict_le_trans F H s _ _ _ (ha hk) (child_hiI F H s _ _ _ _ hi),
        fun hk j hj=>strict_le_trans F H s _ _ _ (ht hk j hj) (child_hiI F H s _ _ _ _ hi)⟩
    cases e with
    | atom i=>
      rcases h with ⟨_,hk,hx,_,_⟩
      rw [hk,hx]
      exact ⟨fun _=>strict_le_trans F H s _ _ _ hw hW,fun h=>False.elim (h.elim (nv_ne F 2 4 (by decide)) (nv_ne F 2 5 (by decide)))⟩
    | constant p=>
      rcases h with ⟨_,h⟩|⟨_,h⟩ <;> rcases h with ⟨_,hk,_,_,_⟩ <;> rw [hk] <;>
        simp [←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F]
    | not p=>
      have hi:=pos_of_one_leI F H s _ hw.1
      rcases h with h|h
      · rcases h with ⟨_,hk,hx,_,_⟩
        rw [hk,hx]
        exact ⟨fun _=>strict_le_trans F H s _ _ _ (lt_add_positiveI F H s _ _ (span_posI F H s _ _)) (child_hiI F H s _ _ _ _ hi),
          fun h=>False.elim (h.elim (nv_ne F 3 4 (by decide)) (nv_ne F 3 5 (by decide)))⟩
      · exact child M.zero hi p hw.2 h
    | all c es|any c es=>
      rcases h with h|⟨i,hi,h⟩
      · rcases h with ⟨_,hk,hx,hc,ht⟩
        rw [hk,hx,hc,ht]
        refine ⟨?_,?_⟩
        · intro h;rcases h with h|h <;> exact False.elim (nv_ne F _ _ (by decide) h)
        · intro _ i hi
          exact strict_le_trans F H s _ _ _ (lt_add_positiveI F H s _ _ (span_posI F H s _ _))
            (child_hiI F H s _ _ _ _ (strict_le_trans F H s _ _ _ hi hw.1))
      · exact child i (strict_le_trans F H s _ _ _ hi hw.1) (es i) (hw.2 i hi) h

def ExactNameCapI (M : Model) (cap : M.Num) (r : MRec M) : Prop :=
  M.le r.hn cap∧∀ i,strict M i r.count→M.le (litNameI M r.x r.step i) cap

theorem shifted_name_boundI (x top : M.Num) (hx : strict M x top) :
    M.le (M.add x (nv M 2)) (suc M top) := by
  have h:=suc_le_suc F _ _ (suc_le_of_strict F _ _ hx)
  rw [suc,suc,suc,add_assoc F H s,←nv_one F H s,nv_add F] at h
  rw [suc,←nv_one F H s]
  exact h

theorem unit_name_capI (cap y p : M.Num) (h : M.le y cap) :
    ExactNameCapI M cap (unitI M y p) := ⟨h,fun i hi=>False.elim (no_strict_zero F i hi)⟩

theorem pair_name_capI (cap y p x q : M.Num) (hy : M.le y cap) (hx : M.le x cap) :
    ExactNameCapI M cap (pairI M y p x q) := by
  refine ⟨hy,?_⟩
  intro i hi
  have hi':i=M.zero:=(strict_one F H s _).mp hi
  simpa [litNameI,pairI,F.B5,F.B3] using hx

theorem gate_name_capI (W B y k x c t j : M.Num) (d : Nat) (e : Tree M)
    (hw : MWell W B d e) (hs : mspec d (mparam M W B W y k x c t) e) :
    ExactNameCapI M (suc M (M.add W (mspan M B d))) (gateRecordI M y k x c t j) := by
  let top:=M.add W (mspan M B d)
  let cap:=suc M top
  have hy:=shifted_name_boundI F H s y top (mspec_interval F H s d (mparam M W B W y k x c t) e hw hs).2
  obtain ⟨ha,hb⟩:=mspec_used_refsI F H s d (mparam M W B W y k x c t) e hw (le_refl F W) hs
  have hx : (k=nv M 2∨k=nv M 3)→M.le (M.add x (nv M 2)) cap :=
    fun hk=>shifted_name_boundI F H s x top (ha hk)
  have hxt : (k=nv M 4∨k=nv M 5)→∀ i,strict M i c→M.le (M.add (M.add x (nv M 2)) (M.mul i t)) cap := by
    intro hk i hi;rw [shift_addrI F H s];exact shifted_name_boundI F H s _ _ (hb hk i hi)
  unfold gateRecordI;dsimp only
  split
  · split
    · exact unit_name_capI F H s _ _ _ hy
    · exact unit_name_capI F H s _ _ _ (F.B9 _)
  · split
    · split
      · exact unit_name_capI F H s _ _ _ hy
      · exact unit_name_capI F H s _ _ _ (F.B9 _)
    · split
      · rename_i hk
        split
        · exact pair_name_capI F H s _ _ _ _ _ hy (hx (Or.inl hk))
        · split
          · exact pair_name_capI F H s _ _ _ _ _ hy (hx (Or.inl hk))
          · exact unit_name_capI F H s _ _ _ (F.B9 _)
      · split
        · rename_i hk
          split
          · exact pair_name_capI F H s _ _ _ _ _ hy (hx (Or.inr hk))
          · split
            · exact pair_name_capI F H s _ _ _ _ _ hy (hx (Or.inr hk))
            · exact unit_name_capI F H s _ _ _ (F.B9 _)
        · split
          · rename_i hk
            split
            · rename_i hj
              exact pair_name_capI F H s _ _ _ _ _ hy (hxt (Or.inl hk) j hj)
            · split
              · exact ⟨hy,fun i hi=>hxt (Or.inl hk) i hi⟩
              · exact unit_name_capI F H s _ _ _ (F.B9 _)
          · split
            · rename_i hk
              split
              · rename_i hj
                exact pair_name_capI F H s _ _ _ _ _ hy (hxt (Or.inr hk) j hj)
              · split
                · exact ⟨hy,fun i hi=>hxt (Or.inr hk) i hi⟩
                · exact unit_name_capI F H s _ _ _ (F.B9 _)
            · exact unit_name_capI F H s _ _ _ (F.B9 _)

theorem row_name_capI (W B D row : M.Num) (d : Nat) (e : Tree M) (r : MRec M)
    (hw : MWell W B d e) (hr : RowChoiceI M W B D row d e r) :
    ExactNameCapI M (suc M (M.add W (mspan M B d))) r := by
  rcases hr with rfl|⟨off,j,ho,hj,he,k,x,c,t,hk,hx,hc,ht,hs,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact unit_name_capI F H s _ _ _ (F.B9 _)
  · exact gate_name_capI F H s W B (M.add W off) k x c t j d e hw hs
  · exact unit_name_capI F H s _ _ _ (shifted_name_boundI F H s _ _ (lt_add_positiveI F H s _ _ (span_posI F H s _ _)))
  · exact pair_name_capI F H s _ _ _ _ _ (le_refl F _) (le_refl F _)

theorem record_literal_namesI (L cap : M.Num) (r : MRec M) (u a b : M.Num)
    (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b)
    (hp : r.hp=M.zero∨r.hp=M.one) (ht : r.pol=M.zero∨r.pol=M.one)
    (hc : ExactNameCapI M cap r) (h1 : M.le M.one cap) :
    ∀ posn name pol,RawLiteralI M (fun j code=>MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b) posn name pol→M.le name cap := by
  let Q:=fun j code=>RecordLayoutI F H s L r a b j code
  let R:=fun j code=>MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b
  have hQR : ∀ j c,Q j c↔R j c := fun j c=>(record_layout_exact F H s L r u a b j c ha).symm
  have huniq:= (recordBlockOK F H s L r u a b ha hp ht).2.2
  let hb:=M.add M.one (litLenI M r.hn)
  let endb:=M.add hb (prefValue F H s r.x r.step r.count)
  let end3:=M.add endb (M.mul (nv M 3) a)
  have hu:=prefValue_unique F H s _ _ _ _ ha.2.1
  obtain ⟨_,h3L,h4L⟩:=record_layout_bounds F H s L r u a b ha
  have headLit : RawLiteralI M R M.one r.hn r.hp := by
    apply rawLiteral_from_litAt F R M.one r.hn r.hp hp
    intro off c h
    exact (hQR _ _).mp (Or.inr (Or.inl ⟨off,rfl,h⟩))
  have tailLit (i : M.Num) (hi : strict M i r.count) :
      RawLiteralI M R (M.add hb (prefValue F H s r.x r.step i)) (litNameI M r.x r.step i) r.pol :=
    rawLiteral_mono M _ _ _ _ _ (fun j c h=>(hQR j c).mp (Or.inr (Or.inr (Or.inl h))))
      (seg_literalI F H s L hb r.x r.step r.count r.pol i (hu ▸ ha.1) hi ht)
  have pad3Lit (i : M.Num) (hi : strict M i a) :
      RawLiteralI M R (M.add endb (prefValue F H s M.zero M.zero i)) M.zero M.one := by
    have h:=rawLiteral_mono M _ _ _ _ _ (fun j c h=>(hQR j c).mp (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (seg_literalI F H s L endb M.zero M.zero a M.one i h3L hi (Or.inr rfl))
    simpa [litNameI,F.B5,F.B3] using h
  have pad4Lit (i : M.Num) (hi : strict M i b) :
      RawLiteralI M R (M.add end3 (prefValue F H s M.one M.zero i)) M.one M.one := by
    have h:=rawLiteral_mono M _ _ _ _ _ (fun j c h=>(hQR j c).mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      (seg_literalI F H s L end3 M.one M.zero b M.one i h4L hi (Or.inr rfl))
    simpa [litNameI,F.B5,F.B3] using h
  intro posn name p hLit
  have hsign : p=M.zero∨p=M.one := by rcases hLit.1 with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]
  have hS : R posn (if p=M.zero then nv M 3 else nv M 2) := by
    rcases hLit.1 with ⟨rfl,h⟩|⟨rfl,h⟩
    · simpa using h
    · simpa [one_ne_zero F H s] using h
  have no0 : (if p=M.zero then nv M 3 else nv M 2)≠M.zero := by
    split <;> exact nv_ne F _ 0 (by decide)
  have no1 : (if p=M.zero then nv M 3 else nv M 2)≠M.one := by
    rw [←nv_one F H s];split <;> exact nv_ne F _ 1 (by decide)
  rcases (hQR _ _).mpr hS with ⟨_,he⟩|⟨off,hat,h⟩|h|h|h|⟨_,he⟩
  · exact False.elim (no0 he)
  · obtain ⟨hoff,hp'⟩:=litAt_sign_inv F H s _ _ _ _ hsign h
    rw [hoff,F.B3] at hat
    subst posn
    obtain ⟨hn,_⟩:=rawLiteral_name_unique F H s R _ _ _ _ _ huniq hLit headLit
    rw [hn];exact hc.1
  · obtain ⟨i,hi,he,hpol⟩:=seg_sign_invI F H s _ _ _ _ _ _ _ _ hsign h
    subst posn
    obtain ⟨hn,_⟩:=rawLiteral_name_unique F H s R _ _ _ _ _ huniq hLit (tailLit i hi)
    rw [hn];exact hc.2 i hi
  · obtain ⟨i,hi,he,hpol⟩:=seg_sign_invI F H s _ _ _ _ _ _ _ _ hsign h
    subst posn
    obtain ⟨hn,_⟩:=rawLiteral_name_unique F H s R _ _ _ _ _ huniq hLit (pad3Lit i hi)
    rw [hn];exact F.B9 _
  · obtain ⟨i,hi,he,hpol⟩:=seg_sign_invI F H s _ _ _ _ _ _ _ _ hsign h
    subst posn
    obtain ⟨hn,_⟩:=rawLiteral_name_unique F H s R _ _ _ _ _ huniq hLit (pad4Lit i hi)
    rw [hn];exact h1
  · exact False.elim (no1 he)

theorem record_head_litI (L : M.Num) (r : MRec M) (u a b : M.Num)
    (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b) (hp : r.hp=M.zero∨r.hp=M.one) :
    RawLiteralI M (fun j code=>MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b) M.one r.hn r.hp := by
  apply rawLiteral_from_litAt F _ _ _ _ hp
  intro off c h
  exact (record_layout_exact F H s L r u a b _ _ ha).mpr (Or.inr (Or.inl ⟨off,rfl,h⟩))

theorem final_row_insideI (B : M.Num) (d : Nat) : strict M (suc M (realRowsI M B d)) (rowsI M B d) := by
  unfold rowsI;rw [slot_widthI F H s (realRowsI M B d)]
  exact (F.B11 _ _).mp (le_refl F _)

theorem last_row_fieldI (W B D L : M.Num) (d : Nat) (e : Tree M) :
    let top:=suc M (M.add W (mspan M B d))
    ∀ f v,RowFieldI M W B D L (suc M (realRowsI M B d)) f v d e↔MRecField M L f v (pairI M top M.one top M.zero) := by
  dsimp only
  intro f v
  constructor
  · rintro (⟨off,ho,j,hj,he,hf⟩|⟨he,hf⟩|⟨_,hf⟩)
    · exact False.elim ((strict_le_trans F H s _ _ _ (row_index_realI F H s B off j d ho hj) (le_suc F _ _ (le_refl F _))).2 he.symm)
    · exact False.elim (((F.B11 _ _).mp (le_refl F _)).2 he.symm)
    · exact hf
  · intro hf;exact Or.inr (Or.inr ⟨rfl,hf⟩)

/-- The literal-name maximum of the actual physical emitted regular rows
is exactly the terminal tautology name. This is not a loose polynomial cap. -/
theorem physical_rows_exact_widthI (W B : M.Num) (d : Nat) (e : Tree M) (Z V : M.Str)
    (hw : MWell W B d e)
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z)
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
       (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z)) :
    let top:=suc M (M.add W (mspan M B d))
    let Q:=fun row=>PhysicalRowCode M V (commonLen M (commonU M W B d)) row
    (∀ row,strict M row (rowsI M B d)→∀ i n p,RawLiteralI M (Q row) i n p→M.le n top)∧
    (∃ i,RawLiteralI M (Q (suc M (realRowsI M B d))) i top M.one) := by
  dsimp only
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  let top:=suc M (M.add W (mspan M B d))
  let Q:=fun row=>PhysicalRowCode M V L row
  have h1 : M.le M.one top := one_le_of_posI F H s _ ((F.B11 _ _).mp (F.B9 _))
  have hrows:=all_rows_populatedI F H s W B d e Z hw hz
  constructor
  · intro row hr i n p hlit
    obtain ⟨r,hchoice,hsmall,u,a,b,ha,hcap,hfield⟩:=rowRecord_commonI F H s W B row d e hw hr
    have hrow:=rowToken_populatedI F H s W B D L row d e Z hz hr r a b hcap hfield
    have he:=physical_record_codeI F H s D rows L row Z V r u a b (commonLen_posI F H s U) hrows hbits hr ha hsmall.hp hsmall.pol hrow
    have hlit' := rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h) hlit
    exact record_literal_namesI F H s L top r u a b ha hsmall.hp hsmall.pol (row_name_capI F H s W B D row d e r hw hchoice) h1 i n p hlit'
  · let row:=suc M (realRowsI M B d)
    let r:=pairI M top M.one top M.zero
    have hr:=final_row_insideI F H s B d
    obtain ⟨_,hP',_,h8⟩:=commonU_boundsI F H s W B d
    have hsmall: RecSmall M U r :=
      pair_smallI F H s U top M.one top M.zero (le_trans F H s _ _ _ hP' (le_common_name F H s U))
      (le_trans F H s _ _ _ hP' (le_common_name F H s U)) (Or.inr rfl) (Or.inl rfl)
      (le_trans F H s _ _ _ h1 hP')
    obtain ⟨u,a,b,ha⟩:=recordArithmetic_total F H s L r.hn r.x r.step r.count (common_len_boundI F H s U r hsmall)
    have hcap:=common_field_boundsI F H s U r u a b hsmall h8 ha
    have hf:=last_row_fieldI F H s W B D L d e
    have hrow:=rowToken_populatedI F H s W B D L row d e Z hz hr r a b hcap
      (fun i v hi=>(hf _ _).trans (recField_exactI F H s L r u a b v i hi ha))
    have he:=physical_record_codeI F H s D rows L row Z V r u a b (commonLen_posI F H s U) hrows hbits hr ha hsmall.hp hsmall.pol hrow
    exact ⟨M.one,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mpr h)
      (record_head_litI F H s L r u a b ha (Or.inr rfl))⟩

/-- Every physical literal token lies between its actual sign and
terminator. This is a grammar condition on literal coordinates. -/
theorem litAt_spanI (name pol off code : M.Num) (h : MLitAt M name pol off code) :
    M.le off (M.add name (nv M 2)) := by
  rcases h with ⟨rfl,_⟩|⟨_,hh,_⟩|⟨rfl,_⟩
  · exact F.B9 _
  · apply le_trans F H s _ _ _ hh
    have he : M.add name (nv M 2)=suc M (suc M name):=slot_widthI F H s name
    rw [he];exact le_suc F _ _ (le_refl F _)
  · exact le_refl F _

theorem seg_spanI (L base start step count pol j code : M.Num)
    (hL : M.le (prefValue F H s start step count) L) (hp : pol=M.zero∨pol=M.one)
    (h : MSegAt M L base start step count pol j code) :
    ∃ i,strict M i count∧ RawLiteralI M (fun k c=>MSegAt M L base start step count pol k c)
      (M.add base (prefValue F H s start step i)) (litNameI M start step i) pol∧
    M.le (M.add base (prefValue F H s start step i)) j∧
    M.le j (M.add (M.add base (prefValue F H s start step i)) (M.add (litNameI M start step i) (nv M 2))) := by
  obtain ⟨i,hi,u,hu,he,off,hoff,hj,hl⟩:=h
  have hU:=prefValue_unique F H s _ _ _ _ he
  subst u
  exact ⟨i,hi,seg_literalI F H s L base start step count pol i hL hi hp,
    hj ▸ F.B8 _ _,hj ▸ add_le_add_left F H s _ _ _ (litAt_spanI F H s _ _ _ _ hl)⟩

def ClauseGrammarI (M : Model) (L : M.Num) (Q : M.Num→M.Num→Prop) : Prop :=
  BlockOK M M.zero L Q∧∃ endp,suc M endp=L∧Q M.zero M.zero∧Q endp M.one∧
    ∀ j c,Q j c→
      (j=M.zero∧c=M.zero)∨(j=endp∧c=M.one)∨
      ∃ i n p,RawLiteralI M Q i n p∧strict M M.zero i∧
        M.le i j∧M.le j (M.add i (M.add n (nv M 2)))∧strict M (M.add i (M.add n (nv M 2))) endp

theorem lit_inside_clauseI (Q : M.Num→M.Num→Prop) (L endp i n p : M.Num)
    (hQ : BlockOK M M.zero L Q) (hend : suc M endp=L)
    (hopen : Q M.zero M.zero) (hclose : Q endp M.one)
    (hlit : RawLiteralI M Q i n p) :
    strict M M.zero i∧strict M (M.add i (M.add n (nv M 2))) endp := by
  have hi : i≠M.zero := by
    intro hi;subst i
    rcases hlit.1 with ⟨_,hs⟩|⟨_,hs⟩
    · exact nv_ne F 3 0 (by decide) (hQ.2.2 _ _ _ hs hopen)
    · exact nv_ne F 2 0 (by decide) (hQ.2.2 _ _ _ hs hopen)
  refine ⟨⟨F.B9 _,Ne.symm hi⟩,?_⟩
  have hj := (hQ.1 _ _ hlit.2.1).2
  rw [zero_add F H s,←hend] at hj
  refine ⟨(F.B11 _ _).mpr hj,?_⟩
  intro he
  have hh : Q endp (nv M 5) := he ▸ hlit.2.1
  exact nv_ne F 5 1 (by decide) ((hQ.2.2 _ _ _ hh hclose).trans (nv_one F H s).symm)

theorem record_clause_grammarI (L : M.Num) (r : MRec M) (u a b : M.Num)
    (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b)
    (hp : r.hp=M.zero∨r.hp=M.one) (ht : r.pol=M.zero∨r.pol=M.one) :
    ClauseGrammarI M L (fun j code=>MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b) := by
  let Q:=fun j code=>MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b
  let hb:=M.add M.one (litLenI M r.hn)
  let endb:=M.add hb (prefValue F H s r.x r.step r.count)
  let end3:=M.add endb (M.mul (nv M 3) a)
  let end4:=M.add end3 (M.mul (nv M 4) b)
  have hQR:=fun j c=>record_layout_exact F H s L r u a b j c ha
  have hQ:=recordBlockOK F H s L r u a b ha hp ht
  have he : L=suc M end4:=record_layout_length F H s L r u a b ha
  have hopen : Q M.zero M.zero := (hQR _ _).mpr (Or.inl ⟨rfl,rfl⟩)
  have hclose : Q end4 M.one := (hQR _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))
  refine ⟨hQ,end4,he.symm,hopen,hclose,?_⟩
  have finish : ∀ i n p j, RawLiteralI M Q i n p→M.le i j→M.le j (M.add i (M.add n (nv M 2)))→
      ∃ i' n' p',RawLiteralI M Q i' n' p'∧strict M M.zero i'∧M.le i' j∧
        M.le j (M.add i' (M.add n' (nv M 2)))∧strict M (M.add i' (M.add n' (nv M 2))) end4 := by
    intro i n p j hl hlo hhi
    obtain ⟨h1,h2⟩:=lit_inside_clauseI F H s Q L end4 i n p hQ he.symm hopen hclose hl
    exact ⟨i,n,p,hl,h1,hlo,hhi,h2⟩
  have hu:=prefValue_unique F H s _ _ _ _ ha.2.1
  obtain ⟨_,h3L,h4L⟩:=record_layout_bounds F H s L r u a b ha
  intro j c h
  rcases (hQR j c).mp h with h|⟨off,hj,h⟩|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inr (finish M.one r.hn r.hp j (record_head_litI F H s L r u a b ha hp)
      (hj ▸ F.B8 _ _) (hj ▸ add_le_add_left F H s _ _ _ (litAt_spanI F H s _ _ _ _ h))))
  · obtain ⟨i,hi,hLit,hlo,hhi⟩:=seg_spanI F H s L hb r.x r.step r.count r.pol j c (hu ▸ ha.1) ht h
    exact Or.inr (Or.inr (finish _ _ _ j (rawLiteral_mono M _ _ _ _ _ (fun k c h=>(hQR k c).mpr (Or.inr (Or.inr (Or.inl h)))) hLit) hlo hhi))
  · obtain ⟨i,hi,hLit,hlo,hhi⟩:=seg_spanI F H s L endb M.zero M.zero a M.one j c h3L (Or.inr rfl) h
    exact Or.inr (Or.inr (finish _ _ _ j (rawLiteral_mono M _ _ _ _ _ (fun k c h=>(hQR k c).mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))) hLit) hlo hhi))
  · obtain ⟨i,hi,hLit,hlo,hhi⟩:=seg_spanI F H s L end3 M.one M.zero b M.one j c h4L (Or.inr rfl) h
    exact Or.inr (Or.inr (finish _ _ _ j (rawLiteral_mono M _ _ _ _ _ (fun k c h=>(hQR k c).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) hLit) hlo hhi))
  · exact Or.inr (Or.inl h)

/-- Every actual row is an internally covered clause: a genuine opening
and closing delimiter and all other tokens in complete literal spans. -/
theorem physical_rows_grammarI (W B : M.Num) (d : Nat) (e : Tree M) (Z V : M.Str)
    (hw : MWell W B d e)
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z)
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
       (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z)) :
    ∀ row,strict M row (rowsI M B d)→
      ClauseGrammarI M (commonLen M (commonU M W B d)) (PhysicalRowCode M V (commonLen M (commonU M W B d)) row) := by
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  have hrows:=all_rows_populatedI F H s W B d e Z hw hz
  intro row hr
  obtain ⟨r,_,hsmall,u,a,b,ha,hcap,hfield⟩:=rowRecord_commonI F H s W B row d e hw hr
  have hrow:=rowToken_populatedI F H s W B D L row d e Z hz hr r a b hcap hfield
  have he:=physical_record_codeI F H s D rows L row Z V r u a b (commonLen_posI F H s U) hrows hbits hr ha hsmall.hp hsmall.pol hrow
  obtain ⟨hQ,endp,hend,hopen,hclose,hcover⟩:=record_clause_grammarI F H s L r u a b ha hsmall.hp hsmall.pol
  refine ⟨⟨fun j c h=>hQ.1 _ _ ((he j c).mp h),
      fun j hlo hhi=>by obtain ⟨c,hc⟩:=hQ.2.1 _ hlo hhi;exact ⟨c,(he j c).mpr hc⟩,
      fun j c c' h h'=>hQ.2.2 _ _ _ ((he j c).mp h) ((he j c').mp h')⟩,
    endp,hend,(he _ _).mpr hopen,(he _ _).mpr hclose,?_⟩
  intro j c h
  rcases hcover j c ((he j c).mp h) with h|h|⟨i,n,p,hlit,hi,hlo,hhi,he'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨i,n,p,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mpr h) hlit,hi,hlo,hhi,he'⟩)
/-- Uniform global raw-token view, independent of the descriptor layout. -/
def GlobalRawCode (M : Model) (V : M.Str) (N j c : M.Num) : Prop :=
  strict M j N∧M.le c (nv M 5)∧RawCodeI M V j c

def RawWindowCode (M : Model) (R : M.Num→M.Num→Prop) (start len j c : M.Num) : Prop :=
  strict M j len∧R (M.add start j) c

def GlobalRawGrammar (M : Model) (R : M.Num→M.Num→Prop) (N : M.Num) : Prop :=
  BlockOK M M.zero N R∧
  ∀ j,strict M j N→∃ start len,strict M M.zero len∧M.le start j∧strict M j (M.add start len)∧
    M.le (M.add start len) N∧ClauseGrammarI M len (RawWindowCode M R start len)

/-- A checker that only addresses the physical raw word and its marked
assignment; no table, machine, or native trace is consulted. -/
def GlobalRawVerifier (M : Model) (V A : M.Str) (N : M.Num) : Prop :=
  M.length V=suc M (M.mul (nv M 3) N)∧M.bit (M.mul (nv M 3) N) V∧
  GlobalRawGrammar M (GlobalRawCode M V N) N∧
  ∃ cap,M.length A=suc M (suc M cap)∧M.bit (suc M cap) A∧
    (∀ start len,ClauseGrammarI M len (RawWindowCode M (GlobalRawCode M V N) start len)→
      ∀ i n p,RawLiteralI M (RawWindowCode M (GlobalRawCode M V N) start len) i n p→M.le n cap)∧
    (∃ start len i p,ClauseGrammarI M len (RawWindowCode M (GlobalRawCode M V N) start len)∧
      RawLiteralI M (RawWindowCode M (GlobalRawCode M V N) start len) i cap p)∧
    ∀ start len,ClauseGrammarI M len (RawWindowCode M (GlobalRawCode M V N) start len)→
      RawHitI M (RawWindowCode M (GlobalRawCode M V N) start len) (fun i=>M.bit i A)

theorem row_window_insideI (rows L row j : M.Num) (hr : strict M row rows) (hj : strict M j L) :
    strict M (M.add (M.add (nv M 11) (M.mul row L)) j) (MTokenCount M rows L) := by
  unfold MTokenCount
  rw [add_assoc F H s]
  have hh:=rect_inside_general F H s row row j L (le_refl F _) hj
  exact add_strict_left F H s _ _ _ (strict_le_trans F H s _ _ _ hh (mul_mono F H s _ _ _ (suc_le_of_strict F _ _ hr)))

theorem row_window_exactI (rows L row : M.Num) (V : M.Str) (hr : strict M row rows) :
    ∀ j c,RawWindowCode M (GlobalRawCode M V (MTokenCount M rows L)) (M.add (nv M 11) (M.mul row L)) L j c↔
      PhysicalRowCode M V L row j c := by
  intro j c
  constructor
  · rintro ⟨hj,_,hc,h⟩;exact ⟨hj,hc,h⟩
  · rintro ⟨hj,hc,h⟩;exact ⟨hj,row_window_insideI F H s rows L row j hr hj,hc,h⟩

theorem clause_grammar_congrI (L : M.Num) (P Q : M.Num→M.Num→Prop)
    (he : ∀ j c,P j c↔Q j c) (h : ClauseGrammarI M L P) : ClauseGrammarI M L Q := by
  obtain ⟨hB,endp,hend,hopen,hclose,hcover⟩:=h
  refine ⟨⟨fun j c h=>hB.1 _ _ ((he j c).mpr h),
    fun j hlo hhi=>by obtain ⟨c,hc⟩:=hB.2.1 _ hlo hhi;exact ⟨c,(he j c).mp hc⟩,
    fun j c c' h h'=>hB.2.2 _ _ _ ((he j c).mpr h) ((he j c').mpr h')⟩,
    endp,hend,(he _ _).mp hopen,(he _ _).mp hclose,?_⟩
  intro j c h
  rcases hcover j c ((he j c).mpr h) with h|h|⟨i,n,p,hlit,hi,hlo,hhi,he'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨i,n,p,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h) hlit,hi,hlo,hhi,he'⟩)

theorem global_tokens_blockI (D rows L : M.Num) (Z V : M.Str)
    (hL : strict M M.zero L)
    (hRows : ∀ row,strict M row rows→BlockOK M M.zero L (fun j c=>MRowToken M D row L j c Z))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M rows L))→(M.bit j V↔MEmitBit M D rows L j Z)) :
    BlockOK M M.zero (MTokenCount M rows L) (GlobalRawCode M V (MTokenCount M rows L)) := by
  refine ⟨fun j c h=>⟨F.B9 _,by simpa [zero_add F H s] using h.1⟩,?_,?_⟩
  · intro j hlo hhi
    rw [zero_add F H s] at hhi
    obtain ⟨c,hc⟩:=fullToken_totalI F H s D rows L Z hL hRows j hhi
    have hb:=fullToken_boundI F H s D rows L j c Z hc
    exact ⟨c,hhi,hb,emitted_rawCodeI F H s D rows L Z V hbits (fullToken_uniqueI F H s D rows L Z hRows) j c hhi hb hc⟩
  · intro j c c' h h'
    exact rawCode_uniqueI F H s V j c c' h.2.1 h'.2.1 h.2.2 h'.2.2

theorem unit_window_exactI (D rows L j c : M.Num) (Z V : M.Str)
    (hRows : ∀ row,strict M row rows→BlockOK M M.zero L (fun j c=>MRowToken M D row L j c Z))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M rows L))→(M.bit j V↔MEmitBit M D rows L j Z))
    (hj : strict M j (nv M 11)) (hc : M.le c (nv M 5)) :
    GlobalRawCode M V (MTokenCount M rows L) j c↔MUnitToken M j c := by
  constructor
  · intro h;exact (physical_units_exactI F H s D rows L Z V hRows hbits j c hj hc).mp h.2.2
  · intro h;exact ⟨strict_le_trans F H s _ _ _ hj (F.B8 _ _),hc,(physical_units_exactI F H s D rows L Z V hRows hbits j c hj hc).mpr h⟩

def UnitLocalI (M : Model) (n j c : M.Num) : Prop :=
  (j=M.zero∧c=M.zero)∨(∃ off,j=M.add M.one off∧MLitAt M n M.zero off c)∨
    (j=M.add n (nv M 4)∧c=M.one)

theorem unitLocal_grammarI (n : M.Num) : ClauseGrammarI M (M.add n (nv M 5)) (UnitLocalI M n) := by
  let Q:=UnitLocalI M n
  let L:=M.add n (nv M 5)
  let endp:=M.add n (nv M 4)
  have he : L=suc M endp := by unfold L endp suc;rw [add_assoc F H s,←nv_one F H s,nv_add F]
  have h1:=singleBlockOK M F M.zero M.zero
  have h2:=litBlockOK F H s M.one n M.zero (Or.inl rfl)
  have h12:=block_appendI F H s M.zero M.one (litLenI M n) _ _ h1 (by simpa [zero_add F H s] using h2)
  have hend : M.add M.one (litLenI M n)=endp := by
    unfold litLenI endp;rw [add_comm F H s M.one _,add_assoc F H s,←nv_one F H s,nv_add F]
  rw [hend] at h12
  have h3:=singleBlockOK M F endp M.one
  have h123:=block_appendI F H s M.zero endp M.one _ _ h12 (by simpa [zero_add F H s] using h3)
  have he' : L=M.add endp M.one := he
  rw [←he'] at h123
  have hQ : BlockOK M M.zero L Q := by
    exact ⟨fun j c h=>h123.1 _ _ (by simpa only [Q,UnitLocalI,or_assoc] using h),
      fun j h0 h1=>by obtain ⟨c,hc⟩:=h123.2.1 _ h0 h1;exact ⟨c,by simpa only [Q,UnitLocalI,or_assoc] using hc⟩,
      fun j c c' h h'=>h123.2.2 _ _ _ (by simpa only [Q,UnitLocalI,or_assoc] using h) (by simpa only [Q,UnitLocalI,or_assoc] using h')⟩
  have hopen : Q M.zero M.zero:=Or.inl ⟨rfl,rfl⟩
  have hclose : Q endp M.one:=Or.inr (Or.inr ⟨rfl,rfl⟩)
  have hlit : RawLiteralI M Q M.one n M.zero := by
    apply rawLiteral_from_litAt F _ _ _ _ (Or.inl rfl)
    intro off c h;exact Or.inr (Or.inl ⟨off,rfl,h⟩)
  obtain ⟨hlo,hhi⟩:=lit_inside_clauseI F H s Q L endp M.one n M.zero hQ he.symm hopen hclose hlit
  refine ⟨hQ,endp,he.symm,hopen,hclose,?_⟩
  intro j c h
  rcases h with h|⟨off,hj,h⟩|h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨M.one,n,M.zero,hlit,hlo,hj ▸ F.B8 _ _,hj ▸ add_le_add_left F H s _ _ _ (litAt_spanI F H s _ _ _ _ h),hhi⟩)
  · exact Or.inr (Or.inl h)

theorem unitLocal_hitI (n : M.Num) (A : M.Num→Prop) :
    RawHitI M (UnitLocalI M n) A↔¬A n := by
  have hQ:=(unitLocal_grammarI F H s n).1
  have hlit : RawLiteralI M (UnitLocalI M n) M.one n M.zero := by
    apply rawLiteral_from_litAt F _ _ _ _ (Or.inl rfl)
    intro off c h;exact Or.inr (Or.inl ⟨off,rfl,h⟩)
  constructor
  · rintro ⟨i,m,p,h,hA⟩
    have hp : p=M.zero∨p=M.one := by rcases h.1 with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]
    have hS : UnitLocalI M n i (if p=M.zero then nv M 3 else nv M 2) := by
      rcases h.1 with ⟨rfl,hsign⟩|⟨rfl,hsign⟩
      · simpa using hsign
      · simpa [one_ne_zero F H s] using hsign
    rcases hS with ⟨_,hc⟩|⟨off,hi,hS⟩|⟨_,hc⟩
    · split at hc <;> exact False.elim (nv_ne F _ 0 (by decide) hc)
    · obtain ⟨hoff,hpol⟩:=litAt_sign_inv F H s _ _ _ _ hp hS
      rw [hoff,F.B3] at hi
      subst i
      obtain ⟨hm,hp⟩:=rawLiteral_name_unique F H s _ _ _ _ _ _ hQ.2.2 h hlit
      rw [hm,hp] at hA
      exact fun h=>one_ne_zero F H s (hA.mp h).symm
    · rw [←nv_one F H s] at hc
      split at hc <;> exact False.elim (nv_ne F _ 1 (by decide) hc)
  · intro h
    exact ⟨M.one,n,M.zero,hlit,⟨fun ha=>False.elim (h ha),fun he=>False.elim (one_ne_zero F H s he.symm)⟩⟩

theorem nv_le_iffI (i j : Nat) : M.le (nv M i) (nv M j)↔i≤j := by
  constructor
  · intro h
    by_cases hh : i≤j
    · exact hh
    · exact False.elim ((nv_strict F j i (by omega)).2 (F.B7 _ _ (nv_le F j i (by omega)) h))
  · exact nv_le F i j

theorem unit_window_localI (D rows L : M.Num) (Z V : M.Str) (n : Nat) (hn : n≤1)
    (hRows : ∀ row,strict M row rows→BlockOK M M.zero L (fun j c=>MRowToken M D row L j c Z))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M rows L))→(M.bit j V↔MEmitBit M D rows L j Z)) :
    ∀ j c,RawWindowCode M (GlobalRawCode M V (MTokenCount M rows L)) (nv M (5*n)) (nv M (n+5)) j c↔UnitLocalI M (nv M n) j c := by
  intro j c
  have hB:= (unitLocal_grammarI F H s (nv M n)).1
  have bound : UnitLocalI M (nv M n) j c→M.le c (nv M 5) := by
    rintro (⟨_,rfl⟩|⟨off,_,h⟩|⟨_,rfl⟩)
    · exact F.B9 _
    · exact litAt_code_boundI F _ _ _ _ h
    · rw [←nv_one F H s];exact nv_le F 1 5 (by decide)
  have hh : ∀ i k : Nat,i<n+5→k≤5→
      (RawWindowCode M (GlobalRawCode M V (MTokenCount M rows L)) (nv M (5*n)) (nv M (n+5)) (nv M i) (nv M k)↔
        UnitLocalI M (nv M n) (nv M i) (nv M k)) := by
    intro i k hi hk
    have ht : 5*n+i<11 := by omega
    unfold RawWindowCode
    rw [nv_add F,unit_window_exactI F H s D rows L _ _ Z V hRows hbits (nv_strict F _ _ ht) (nv_le F _ _ hk)]
    simp only [nv_strict F _ _ hi,true_and]
    have hn' : n=0∨n=1 := by omega
    have hi' : i=0∨i=1∨i=2∨i=3∨i=4∨i=5 := by omega
    have hk' : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
    -- The literal's stroke offset must also be among the first five numerals.
    have step : ∀ o, M.add M.one o=nv M i→∃ a,a<6∧o=nv M a := by
      intro o ho
      have ho' : M.le o (nv M i) := by rw [←ho,add_comm F H s];exact F.B8 _ _
      exact numeral_strict_exhaust F o 6 (strict_le_trans F H s _ _ _ (by
        apply le_strict_trans F H s _ _ _ ho';exact nv_strict F i 6 (by omega)) (le_refl F _))
    have hLit : (∃ off,nv M i=M.add M.one off∧MLitAt M (nv M n) M.zero off (nv M k))↔
      ∃ a : Nat,a<6∧i=1+a∧MLitAt M (nv M n) M.zero (nv M a) (nv M k) := by
      constructor
      · rintro ⟨off,ho,h⟩
        obtain ⟨a,ha,rfl⟩:=step off ho.symm
        refine ⟨a,ha,?_,h⟩
        rw [←nv_one F H s,nv_add F] at ho
        exact (nv_eq_iffI F _ _).mp ho
      · rintro ⟨a,ha,rfl,h⟩
        exact ⟨nv M a,by rw [←nv_one F H s,nv_add F],h⟩
    have hLit' : (∃ a : Nat,a<6∧i=1+a∧MLitAt M (nv M n) M.zero (nv M a) (nv M k))↔
        i≠0∧MLitAt M (nv M n) M.zero (nv M (i-1)) (nv M k) := by
      constructor
      · rintro ⟨a,ha,he,hl⟩
        have hh : i-1=a := by omega
        exact ⟨by omega,hh.symm ▸ hl⟩
      · rintro ⟨hi',hl⟩
        exact ⟨i-1,by omega,by omega,hl⟩
    unfold UnitLocalI
    rw [hLit,hLit']
    rcases hn' with rfl|rfl <;> rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | omega | (simp [MUnitToken,MLitAt,←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F,nv_add F,suc,nv_le_iffI F H s] <;> decide)
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩:=numeral_strict_exhaust F j _ h.1
    obtain ⟨k,hk,rfl⟩:=numeral_exhaust F c 5 h.2.2.1
    exact (hh i k hi hk).mp h
  · intro h
    have hj:strict M j (nv M (n+5)) := by
      have hh:strict M j (M.add M.zero (M.add (nv M n) (nv M 5))) := (hB.1 _ _ h).2
      rwa [zero_add F H s,nv_add F] at hh
    obtain ⟨i,hi,rfl⟩:=numeral_strict_exhaust F j _ hj
    obtain ⟨k,hk,rfl⟩:=numeral_exhaust F c 5 (bound h)
    exact (hh i k hi hk).mpr h

theorem emitted_global_grammarI (W B : M.Num) (d : Nat) (e : Tree M) (Z V : M.Str)
    (hw : MWell W B d e)
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z)
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
       (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z)) :
    let N:=MTokenCount M (rowsI M B d) (commonLen M (commonU M W B d))
    GlobalRawGrammar M (GlobalRawCode M V N) N := by
  dsimp only
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  let N:=MTokenCount M rows L
  let R:=GlobalRawCode M V N
  have hL:=commonLen_posI F H s U
  have hrows:=all_rows_populatedI F H s W B d e Z hw hz
  have hgram:=physical_rows_grammarI F H s W B d e Z V hw hz hbits
  have hunit : ∀ n:Nat,n≤1→ClauseGrammarI M (nv M (n+5)) (RawWindowCode M R (nv M (5*n)) (nv M (n+5))) := by
    intro n hn
    have hg:=unitLocal_grammarI F H s (nv M n)
    rw [nv_add F] at hg
    exact clause_grammar_congrI F H s _ _ _ (fun j c=>(unit_window_localI F H s D rows L Z V n hn hrows hbits j c).symm) hg
  refine ⟨global_tokens_blockI F H s D rows L Z V hL hrows hbits,?_⟩
  intro j hj
  by_cases hj11 :strict M j (nv M 11)
  · by_cases hj5 :strict M j (nv M 5)
    · refine ⟨M.zero,nv M 5,nv_strict F 0 5 (by decide),F.B9 _,by simpa [zero_add F H s] using hj5,?_,?_⟩
      · rw [zero_add F H s];exact le_trans F H s _ _ _ (nv_le F 5 11 (by decide)) (F.B8 _ _)
      · exact hunit 0 (by decide)
    · have h5 : M.le (nv M 5) j := by
        by_cases h : j=nv M 5
        · rw [h];exact le_refl F _
        · exact (strict_other F _ _ hj5 h).1
      refine ⟨nv M 5,nv M 6,nv_strict F 0 6 (by decide),h5,by rw [nv_add F];exact hj11,?_,?_⟩
      · rw [nv_add F];exact F.B8 _ _
      · exact hunit 1 (by decide)
  · have h11 : M.le (nv M 11) j := by
      by_cases h : j=nv M 11
      · rw [h];exact le_refl F _
      · exact (strict_other F _ _ hj11 h).1
    obtain ⟨t,ht⟩:=(le_difference F H s (nv M 11) j).mp h11
    have ht' : strict M t (M.mul rows L) := by
      apply strict_cancel_add_left F H s (nv M 11) _ _
      rwa [ht]
    obtain ⟨r,_,off,_,he,ho⟩:=ATGPaperIIICNBare.divmod_total F H s t L hL
    rw [mul_comm F H s L r] at he
    have hr : strict M r rows := by
      by_cases hh : strict M r rows
      · exact hh
      · have hge : M.le rows r := by
          by_cases h : r=rows
          · rw [h];exact le_refl F _
          · exact (strict_other F _ _ hh h).1
        have hh':=le_trans F H s _ _ _ (mul_mono F H s _ _ L hge) (F.B8 (M.mul r L) off)
        rw [←he] at hh'
        exact False.elim (ht'.2 (F.B7 _ _ ht'.1 hh'))
    let start:=M.add (nv M 11) (M.mul r L)
    have hj' : j=M.add start off := by rw [←ht,he,add_assoc F H s]
    refine ⟨start,L,hL,hj' ▸ F.B8 _ _,?_,?_,?_⟩
    · rw [hj'];exact add_strict_left F H s _ _ _ ho
    · unfold start MTokenCount
      rw [add_assoc F H s,←suc_mul F H s]
      exact add_le_add_left F H s _ _ _ (mul_mono F H s _ _ _ (suc_le_of_strict F _ _ hr))
    · exact clause_grammar_congrI F H s _ _ _ (fun j c=>(row_window_exactI F H s rows L r V hr j c).symm) (hgram r hr)

theorem global_verifier_to_physicalI (W B : M.Num) (d : Nat) (e : Tree M) (Z V A : M.Str)
    (hw : MWell W B d e)
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z)
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
       (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z))
    (h : GlobalRawVerifier M V A (MTokenCount M (rowsI M B d) (commonLen M (commonU M W B d)))) :
    ¬M.bit M.zero A∧¬M.bit M.one A∧
    ∀ row,strict M row (rowsI M B d)→RawHitI M (PhysicalRowCode M V (commonLen M (commonU M W B d)) row) (fun i=>M.bit i A) := by
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  let N:=MTokenCount M rows L
  let R:=GlobalRawCode M V N
  obtain ⟨cap,_,_,_,_,hall⟩:=h.2.2.2
  have hrows:=all_rows_populatedI F H s W B d e Z hw hz
  have hgram:=physical_rows_grammarI F H s W B d e Z V hw hz hbits
  have hu : ∀ n:Nat,n≤1→¬M.bit (nv M n) A := by
    intro n hn
    have he:=unit_window_localI F H s D rows L Z V n hn hrows hbits
    have hg:=unitLocal_grammarI F H s (nv M n)
    rw [nv_add F] at hg
    have hc:=clause_grammar_congrI F H s _ _ _ (fun j c=>(he j c).symm) hg
    obtain ⟨i,x,p,hlit,hs⟩:=hall _ _ hc
    exact (unitLocal_hitI F H s (nv M n) (fun i=>M.bit i A)).mp ⟨i,x,p,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h) hlit,hs⟩
  refine ⟨hu 0 (by decide),by simpa [nv_one F H s] using hu 1 (by decide),?_⟩
  intro row hr
  have he:=row_window_exactI F H s rows L row V hr
  have hg:=clause_grammar_congrI F H s _ _ _ (fun j c=>(he j c).symm) (hgram row hr)
  obtain ⟨i,x,p,hlit,hs⟩:=hall _ _ hg
  exact ⟨i,x,p,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h) hlit,hs⟩

theorem native_global_raw_reverseI (k : PaperI.Native.Kind) (ν : NEnv M) (W B : M.Num)
    (Z V A : M.Str)
    (hw : MWell W B (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k))
       (expandM M ν W s (PaperI.RankFormula.validNativeTraceFormula k)))
    (hz : let p:=PaperI.RankFormula.validNativeTraceFormula k; let d:=formulaDepth p
      PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W s p) Z)
    (hbits : let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k); let U:=commonU M W B d
      ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M U)))→
       (M.bit j V↔MEmitBit M (commonD M U) (rowsI M B d) (commonLen M U) j Z))
    (h : let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)
      GlobalRawVerifier M V A (MTokenCount M (rowsI M B d) (commonLen M (commonU M W B d)))) :
    ∃ T : M.Str,M.length T=W ∧
      (∀ j,strict M j W→(M.bit j T↔M.bit (M.add j (nv M 2)) A)) ∧
      Eval M ν (replaceTrace M s T) (PaperI.RankFormula.validNativeTraceFormula k) := by
  let p:=PaperI.RankFormula.validNativeTraceFormula k
  let d:=formulaDepth p
  let e:=expandM M ν W s p
  obtain ⟨h0,h1,hrows⟩:=global_verifier_to_physicalI F H s W B d e Z V A hw hz hbits h
  exact native_rows_reverseI F H s k ν W B Z V A hw hz hbits h0 h1 hrows

end Reverse
#print axioms slot_widthI
#print axioms active_node_fieldI
#print axioms active_row_fieldI
#print axioms root_row_fieldI
#print axioms root_row_insideI
#print axioms row_lt_totalI
#print axioms physical_known_recordI
#print axioms physical_rows_imply_slotsI
#print axioms expandM_virtualI
#print axioms native_virtual_markerI
#print axioms shifted_trace_projectionI
#print axioms native_rows_reverseI
#print axioms lt_add_positiveI
#print axioms mspec_used_refsI
#print axioms shifted_name_boundI
#print axioms unit_name_capI
#print axioms pair_name_capI
#print axioms gate_name_capI
#print axioms row_name_capI
#print axioms record_literal_namesI
#print axioms record_head_litI
#print axioms final_row_insideI
#print axioms last_row_fieldI
#print axioms physical_rows_exact_widthI
#print axioms litAt_spanI
#print axioms seg_spanI
#print axioms lit_inside_clauseI
#print axioms record_clause_grammarI
#print axioms physical_rows_grammarI
#print axioms row_window_insideI
#print axioms row_window_exactI
#print axioms clause_grammar_congrI
#print axioms global_tokens_blockI
#print axioms unit_window_exactI
#print axioms unitLocal_grammarI
#print axioms unitLocal_hitI
#print axioms nv_le_iffI
#print axioms unit_window_localI
#print axioms emitted_global_grammarI
#print axioms global_verifier_to_physicalI
#print axioms native_global_raw_reverseI
end PaperI.PrefixReverse
