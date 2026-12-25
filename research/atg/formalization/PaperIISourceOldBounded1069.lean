import PaperIISourceOldBinding1069

/-! Old bounded formula interpretation in the actual represented source
reduct, with finite typed old-variable bindings and intrinsic minimizers. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceOldBinding1069
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII.OldBoundedCompiler ATG.PaperII.SourceBoundedCoord1069
open ATG.PaperII.ActualOldLanguageReduct1068
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVLanguage ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVBase
noncomputable section

theorem oldTerm_eval (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx)(a:ATG.TwoSorted.NTerm):
    ev (model U g cl) (qen r) (realizeTerm (OldBoundedCompiler.oldTerm v a))=
      ATG.TwoSorted.evalTerm (oldModel U g cl) (numEnv U g cl v r) (strEnv U g cl v r) a:=by
  induction a with
  | var i=>exact (numEnv_eval U g cl v r i).symm
  | zero=>
    exact numTerm_exact (model U g cl) (qen r)
      (fun i=>baseTerm (v.num i)) (stringTerm v) ATG.TwoSorted.NTerm.zero
  | one=>
    exact numTerm_exact (model U g cl) (qen r)
      (fun i=>baseTerm (v.num i)) (stringTerm v) ATG.TwoSorted.NTerm.one
  | add a b ha hb=>
    change (oldModel U g cl).add
      (ev (model U g cl) (qen r) (realizeTerm (OldBoundedCompiler.oldTerm v a)))
      (ev (model U g cl) (qen r) (realizeTerm (OldBoundedCompiler.oldTerm v b)))=_
    rw [ha,hb]
    rfl
  | mul a b ha hb=>
    change (oldModel U g cl).mul
      (ev (model U g cl) (qen r) (realizeTerm (OldBoundedCompiler.oldTerm v a)))
      (ev (model U g cl) (qen r) (realizeTerm (OldBoundedCompiler.oldTerm v b)))=_
    rw [ha,hb]
    rfl
  | length i=>
    simp only [ATG.TwoSorted.evalTerm]
    rw [strEnv_eval U g cl v r i]
    unfold OldBoundedCompiler.oldTerm oldBase baseTerm sizeTerm stringTerm
    split
    · rename_i h
      exact False.elim (Ty.noConfusion (h.symm.trans (v.strType i)))
    · rename_i h
      rfl

theorem eval_bound (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx)(t:ATG.TwoSorted.NTerm)(z:TRep U g .num):
    (oldModel U g cl).le (qrep z.1 z.2)
      (ATG.TwoSorted.evalTerm (oldModel U g cl) (numEnv U g cl v r) (strEnv U g cl v r) t) ↔
      U.mem (fun x=>z.1 x≤(oldBase v t).op.run (fun j=>(r j).1 x)):=by
  rw [←oldTerm_eval U g cl v r t]
  let b:=OldBoundedCompiler.oldTerm v t
  let c:=ActualOldLanguageReduct1068.wk .num b
  have he:ev (model U g cl) (qen (rpush .num z r)) (realizeTerm c)=
      ev (model U g cl) (qen r) (realizeTerm b):=by
    rw [push_coord cl]
    exact wk_exact _ _ _ _
  have hle:=le_exact (model U g cl) (qen (rpush .num z r)) (.var 0) c
  have hc:=atom_coord U g cl (.le (.var 0) c) (rpush .num z r)
  have hx:cnSat (model U g cl) (qen (rpush .num z r)) (.le (.var 0) c)↔
      (oldModel U g cl).le (qrep z.1 z.2) (ev (model U g cl) (qen r) (realizeTerm b)):=by
    rw [hle,he];rfl
  rw [←hx]
  change cnSat (model U g cl) _ (fromMatrix (.le (.var 0) c))↔_
  rw [hc]
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hh
  · rw [rpush_env,realizeMatrix,eval_le] at hh
    change z.1 x≤eval (extend (z.1 x) (fun j=>(r j).1 x)) (realizeTerm c) at hh
    have ha:eval (extend (z.1 x) (fun j=>(r j).1 x)) (realizeTerm c)=
      eval (fun j=>(r j).1 x) (realizeTerm b):=by
      simpa only [ev_std] using (wk_exact Std (fun j=>(r j).1 x) (z.1 x) b (s:=.num))
    rw [ha,oldTerm_value] at hh
    simpa only [oldBase_value] using hh
  · rw [rpush_env,realizeMatrix,eval_le]
    change z.1 x≤eval (extend (z.1 x) (fun j=>(r j).1 x)) (realizeTerm c)
    have ha:eval (extend (z.1 x) (fun j=>(r j).1 x)) (realizeTerm c)=
      eval (fun j=>(r j).1 x) (realizeTerm b):=by simpa only [ev_std] using (wk_exact Std (fun j=>(r j).1 x) (z.1 x) b (s:=.num))
    rw [ha,oldTerm_value]
    simpa only [oldBase_value] using hh

-- Each old bounded formula admits the exact coordinate reading in the
-- actual reduct. The unbounded string quantifiers have NOT been collapsed.
theorem old_bounded_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (p:ATG.TwoSorted.Formula):
    ∀ {k:Nat}{ctx:Fin k→Ty}(v:Binding ctx)(r:REnv U g ctx),
    ATG.TwoSorted.Eval (oldModel U g cl) (numEnv U g cl v r) (strEnv U g cl v r) p↔
    U.mem (fun x=>ATG.TwoSorted.Eval PaperI.NativeFormula.listModel
      (oldNum v (fun j=>(r j).1 x)) (oldStr v (fun j=>(r j).1 x)) p):=by
  induction p with
  | falsum=>intros;exact ⟨False.elim,U.proper⟩
  | truth=>intros;exact ⟨fun _=>U.whole,fun _=>True.intro⟩
  | eq a b=>
    intro k ctx v r
    rw [ATG.TwoSorted.Eval,←oldTerm_eval U g cl v r a,←oldTerm_eval U g cl v r b]
    rw [←cn_equal]
    change cnSat (model U g cl) (qen r) (fromMatrix (.equal (OldBoundedCompiler.oldTerm v a) (OldBoundedCompiler.oldTerm v b)))↔_
    rw [atom_coord U g cl]
    simp only [realizeMatrix,satisfies,oldTerm_value,ATG.TwoSorted.Eval]
  | strEq a b=>
    intro k ctx v r
    rw [ATG.TwoSorted.Eval,strEnv_eval U g cl v r a,strEnv_eval U g cl v r b]
    rw [←cn_equal]
    change cnSat (model U g cl) (qen r) (fromMatrix (.equal (stringTerm v a) (stringTerm v b)))↔_
    rw [atom_coord U g cl]
    simp only [realizeMatrix,satisfies,stringTerm_value,ATG.TwoSorted.Eval,oldStr,Subtype.val_inj]
  | le a b=>
    intro k ctx v r
    rw [ATG.TwoSorted.Eval,←oldTerm_eval U g cl v r a,←oldTerm_eval U g cl v r b]
    unfold oldModel
    rw [←le_exact]
    change cnSat (model U g cl) (qen r) (fromMatrix (.le (OldBoundedCompiler.oldTerm v a) (OldBoundedCompiler.oldTerm v b)))↔_
    rw [atom_coord U g cl]
    simp only [realizeMatrix,eval_le,oldTerm_value,ATG.TwoSorted.Eval,PaperI.NativeFormula.listModel]
    rfl
  | bit a b=>
    intro k ctx v r
    rw [ATG.TwoSorted.Eval,←oldTerm_eval U g cl v r a,strEnv_eval U g cl v r b]
    unfold oldModel
    rw [←bit_exact]
    change cnSat (model U g cl) (qen r) (fromMatrix (.bit (OldBoundedCompiler.oldTerm v a) (stringTerm v b)))↔_
    rw [atom_coord U g cl]
    simp [realizeMatrix,eval_bit,oldTerm_value,stringTerm_value,ATG.TwoSorted.Eval,oldStr,
      ATG.NonstandardStrings.rawBit,PaperI.NativeFormula.listModel,List.getD_eq_getElem?_getD]
  | not p hp=>
    intro k ctx v r
    simp only [ATG.TwoSorted.Eval,hp,ATG.PaperII.BoundedSearchTransfer.complement_iff]
  | and p q hp hq=>
    intro k ctx v r
    simp only [ATG.TwoSorted.Eval,hp,hq]
    exact ⟨fun h=>U.inter h.1 h.2,fun h=>⟨U.mono (fun _ h=>h.1) h,U.mono (fun _ h=>h.2) h⟩⟩
  | or p q hp hq=>
    intro k ctx v r
    simp only [ATG.TwoSorted.Eval,hp,hq]
    exact ⟨fun h=>h.elim (fun ha=>U.mono (fun _ x=>Or.inl x) ha) (fun hb=>U.mono (fun _ x=>Or.inr x) hb),U.split⟩
  | implies p q hp hq=>
    intro k ctx v r
    simp only [ATG.TwoSorted.Eval,hp,hq]
    exact large_imp U _ _
  | someLE t p hp=>
    intro k ctx v r
    constructor
    · rintro ⟨z,hz,he⟩
      let Z:=chooseRep z
      have hZ:=chooseRep_eq z
      rw [←hZ] at hz he
      have hb:=(eval_bound U g cl v r t Z).mp hz
      rw [←numEnv_bind U g cl v r Z,←strEnv_bind U g cl v r Z] at he
      have hh:=(hp (bindNumber v) (rpush .num Z r)).mp he
      apply U.mono _ (U.inter hb hh)
      intro x hx
      refine ⟨Z.1 x,?_,?_⟩
      · simpa only [oldBase_value] using hx.1
      · simpa only [rpush_env,bind_num,bind_str] using hx.2
    · intro h
      let b:=Base.add (oldBase v t) Base.one
      let p':=translate (bindNumber v) p
      have hE:U.mem (fun x=>bsat (fun j=>(r j).1 x) (.ex b p')):=by
        apply U.mono _ h
        intro x hx
        change ∃ z < (b.op.run (fun j=>(r j).1 x):Nat),bsat _ p'
        obtain ⟨z,hz,hp⟩:=hx
        refine ⟨z,?_,?_⟩
        · simpa [b,Base.op,badd,bconst,oldBase_value] using Nat.lt_succ_of_le hz
        · change bsat _ (translate (bindNumber v) p)
          rw [translate_exact,bind_num,bind_str]
          exact hp
      let Z:=witness U g cl r b p'
      have hW:=U.mono (fun x hx=>witness_exact U g cl r b p' x hx) hE
      refine ⟨qrep Z.1 Z.2,(eval_bound U g cl v r t Z).mpr ?_,?_⟩
      · apply U.mono _ hW
        intro x hx
        have hh:=hx.1
        simpa [Z,b,Base.op,badd,bconst,Nat.lt_succ_iff] using hh
      · rw [←numEnv_bind U g cl v r Z,←strEnv_bind U g cl v r Z]
        apply (hp (bindNumber v) (rpush .num Z r)).mpr
        apply U.mono _ hW
        intro x hx
        exact (translate_exact p (bindNumber v) _).mp hx.2
  | allLE t p hp=>
    intro k ctx v r
    constructor
    · intro h
      by_contra hn
      have hno:= (ATG.PaperII.BoundedSearchTransfer.complement_iff U _).mpr hn
      have hE:U.mem (fun x=>ATG.TwoSorted.Eval PaperI.NativeFormula.listModel
        (oldNum v (fun j=>(r j).1 x)) (oldStr v (fun j=>(r j).1 x)) (.someLE t (.not p))) :=by
        apply U.mono _ hno
        intro x hx
        simp only [ATG.TwoSorted.Eval] at hx ⊢
        push_neg at hx
        exact hx
      let b:=Base.add (oldBase v t) Base.one
      let p':=BFormula.neg (translate (bindNumber v) p)
      have hB:U.mem (fun x=>bsat (fun j=>(r j).1 x) (.ex b p')):=by
        apply U.mono _ hE
        intro x hx
        obtain ⟨z,hz,hp⟩:=hx
        refine ⟨z,?_,?_⟩
        · simpa [b,Base.op,badd,bconst,oldBase_value] using Nat.lt_succ_of_le hz
        · change ¬bsat _ (translate (bindNumber v) p)
          rw [translate_exact,bind_num,bind_str];exact hp
      let Z:=witness U g cl r b p'
      have hW:=U.mono (fun x hx=>witness_exact U g cl r b p' x hx) hB
      have hl:=(eval_bound U g cl v r t Z).mpr (U.mono (fun x hx=>by
        have hh:=hx.1
        simpa [Z,b,Base.op,badd,bconst,Nat.lt_succ_iff] using hh) hW)
      have he:=h (qrep Z.1 Z.2) hl
      rw [←numEnv_bind U g cl v r Z,←strEnv_bind U g cl v r Z] at he
      have hc:=(hp (bindNumber v) (rpush .num Z r)).mp he
      exact U.not_both hc (U.mono (fun x hx=>fun hh=>hx.2 ((translate_exact p (bindNumber v) _).mpr hh)) hW)
    · intro h z hz
      let Z:=chooseRep z
      have hZ:=chooseRep_eq z
      rw [←hZ] at hz ⊢
      have hb:=(eval_bound U g cl v r t Z).mp hz
      rw [←numEnv_bind U g cl v r Z,←strEnv_bind U g cl v r Z]
      apply (hp (bindNumber v) (rpush .num Z r)).mpr
      apply U.mono _ (U.inter h hb)
      intro x hx
      have hh:=hx.1 (Z.1 x) (by simpa only [oldBase_value] using hx.2)
      simpa only [rpush_env,bind_num,bind_str] using hh

#print axioms oldTerm_eval
#print axioms eval_bound
#print axioms old_bounded_coord
end
end ATG.PaperII.SourceOldBinding1069
