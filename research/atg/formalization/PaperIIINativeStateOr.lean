import PaperIIINativeSelectorEdgeSound

namespace ATGPaperIIINativeStateOr
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIINativeSelectorEdge ATGPaperIIINativeSelectorEdgeSound
open ATG.GuardedResourcePrograms hiding pairM
set_option linter.unusedSimpArgs false

def staticSymbol (n h a : E) : P :=
  or (and (eq h zero) (eq a zero))
    (or (and (eq h (succ n)) (eq a (numeral 3)))
      (existsN n fun j=>and (lt j n) (and (eq h (succ j))
        (or (and (PaperI.NativeFormula.not (bit j 0)) (eq a one))
            (and (bit j 0) (eq a (numeral 2)))))))

def staticTerm (q n T i c h h0 h1 l a d0 d1 : E) : P :=
  and (le c (succ q)) (and (le h (succ n))
    (and (le h0 i) (and (le h0 T) (and (le h1 i) (and (le h1 T)
      (and (le l i) (and (le l T) (and (staticSymbol n h a) (and (le a (numeral 3))
        (and (le d0 (numeral 2)) (le d1 (numeral 2))))))))))))

def staticFormula : Formula :=
  staticTerm (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) (free 6)
    (free 7) (free 8) (free 9) (free 10) (free 11) 0

def staticEnv {M : Model} (q n T i : M.Num) (S : Selector M) : NEnv M :=
  fun j=>if j=0 then q else if j=1 then n else if j=2 then T else if j=3 then i
    else if j=4 then S.c else if j=5 then S.h else if j=6 then S.h0 else if j=7 then S.h1
    else if j=8 then S.l else if j=9 then S.insym else if j=10 then S.d0 else S.d1

theorem staticFormula_sem (M : Model) (q n T i : M.Num) (S : Selector M) (s : SEnv M) :
    Eval M (staticEnv q n T i S) s staticFormula ↔ StaticSelected M q n T i (s 0) S := by
  simp only [staticFormula,staticTerm,staticSymbol,staticEnv,StaticSelected,symbolM,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,
    existsN,lt,le,eq,zero,one,succ,numeral,free,bit,add,Eval,evalTerm,push,evalNatTerm_generic]
  simp
  exact Iff.rfl

/-- Fixed code's finite destination table; no supplied computed trace.
    Each enumerated row is the original concrete code row. -/
def fixedDestTable (C : Code) (r d : E) : P :=
  (List.range C.rows.length).foldr
    (fun k p=>or (and (eq r (numeral k)) (eq d (numeral (C.rows.getD k (defaultRow C.q)).dest))) p)
    (fun _=>.falsum)

theorem fixedDestTable_sem (M : Model) (C : Code) (r d : E) (depth : Nat)
    (n : NEnv M) (s : SEnv M) :
    Eval M n s (fixedDestTable C r d depth) ↔
      ∃ k<C.rows.length,evalTerm M n s (r depth)=nv M k ∧
        evalTerm M n s (d depth)=nv M (C.rows.getD k (defaultRow C.q)).dest := by
  unfold fixedDestTable
  have H (L : List Nat) :
      Eval M n s ((L.foldr
        (fun k p=>or (and (eq r (numeral k)) (eq d (numeral (C.rows.getD k (defaultRow C.q)).dest))) p)
        (fun _=>.falsum)) depth) ↔
      ∃ k∈L,evalTerm M n s (r depth)=nv M k ∧
        evalTerm M n s (d depth)=nv M (C.rows.getD k (defaultRow C.q)).dest := by
    induction L with
    | nil => simp [Eval]
    | cons k ks ih =>
      simp only [List.foldr_cons,PaperI.NativeFormula.or,PaperI.NativeFormula.and,eq,numeral,Eval,evalNatTerm_generic]
      change ((_ ∧ _) ∨ Eval M n s ((ks.foldr
        (fun k p=>or (and (eq r (numeral k)) (eq d (numeral (C.rows.getD k (defaultRow C.q)).dest))) p)
        (fun _=>.falsum)) depth)) ↔ _
      rw [ih]
      simp [List.mem_cons,or_and_right,exists_or]
      rfl
  simpa only [List.mem_range] using H (List.range C.rows.length)

def scanIndex (c a u v : E) : E :=
  add (mul c (numeral 36)) (add (mul (numeral 3) (add (mul (numeral 3) a) u)) v)

def destTerm (C : Code) (c a d0 d1 d : E) : P :=
  or (and (lt c (numeral C.q)) (fixedDestTable C (scanIndex c a d0 d1) d))
    (and (le (numeral C.q) c) (eq d c))

def destFormula (C : Code) : Formula :=
  destTerm C (free 0) (free 1) (free 2) (free 3) (free 4) 0

def destEnv {M : Model} (S : Selector M) (d : M.Num) : NEnv M :=
  fun i=>if i=0 then S.c else if i=1 then S.insym else if i=2 then S.d0 else if i=3 then S.d1 else d

def Dest (M : Model) (C : Code) (S : Selector M) (d : M.Num) : Prop :=
  (strict M S.c (nv M C.q) ∧ ∃ k<C.rows.length,
      scanRowM M S.c S.insym S.d0 S.d1=nv M k ∧ d=nv M (C.rows.getD k (defaultRow C.q)).dest) ∨
  (M.le (nv M C.q) S.c ∧ d=S.c)

theorem destFormula_sem (M : Model) (C : Code) (S : Selector M) (d : M.Num) (s : SEnv M) :
    Eval M (destEnv S d) s (destFormula C) ↔ Dest M C S d := by
  simp only [destFormula,destTerm,PaperI.NativeFormula.or,PaperI.NativeFormula.and,lt,le,eq,free,Eval,evalTerm,
    numeral,evalNatTerm_generic,destEnv,if_true,if_false,Nat.one_ne_zero,Dest]
  rw [fixedDestTable_sem]
  rfl

theorem dest_total_unique (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (E0 : Bits) (C : Code) (hp : parseMarked .search E0=some C)
    (S : Selector M) (hc : M.le S.c (nv M (C.q+1))) (ha : M.le S.insym (nv M 3))
    (h0 : M.le S.d0 (nv M 2)) (h1 : M.le S.d1 (nv M 2)) :
    ∃ d,M.le d (nv M (C.q+1)) ∧ Dest M C S d ∧ ∀ d',Dest M C S d'→d'=d := by
  let BF := basic_facts M HV s
  by_cases live:strict M S.c (nv M C.q)
  · obtain ⟨c,hc',hcEq⟩ := numeral_strict_exhaust BF S.c C.q live
    obtain ⟨a,ha',haEq⟩ := numeral_exhaust BF S.insym 3 ha
    obtain ⟨u,hu,huEq⟩ := numeral_exhaust BF S.d0 2 h0
    obtain ⟨v,hv,hvEq⟩ := numeral_exhaust BF S.d1 2 h1
    let k:=36*c+9*a+3*u+v
    have hkrow : k<C.rows.length := by
      rw [(parseMarked_rows hp).1,search_scans]; dsimp [k]; omega
    have hrowmem : C.rows.getD k (defaultRow C.q)∈C.rows := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hkrow]; exact List.getElem_mem _
    have hrow := ((parseMarked_rows hp).2 _ hrowmem).1
    have hindex : scanRowM M S.c S.insym S.d0 S.d1=nv M k := by
      rw [hcEq,haEq,huEq,hvEq,ATGPaperIIIGenericScanStep.scanRowM_nv M BF]
    refine ⟨nv M (C.rows.getD k (defaultRow C.q)).dest,nv_le BF _ _ hrow,Or.inl ⟨live,k,hkrow,hindex,rfl⟩,?_⟩
    intro d' H
    rcases H with ⟨_,k',_,hidx,he⟩|⟨hfr,_⟩
    · have eq := (numeral_eq BF _ _).mp (hidx.symm.trans hindex)
      subst k'; exact he
    · exact False.elim (live.2 (BF.B7 _ _ live.1 hfr))
  · have hfr : M.le (nv M C.q) S.c := by
      rcases BF.B10 S.c (nv M C.q) with h|h
      · have he : S.c=nv M C.q := Classical.byContradiction (fun he=>live ⟨h,he⟩)
        rw [he]; exact le_refl BF _
      · exact h
    refine ⟨S.c,hc,Or.inr ⟨hfr,rfl⟩,?_⟩
    intro d' H
    rcases H with ⟨hl,_⟩|⟨_,he⟩
    · exact False.elim (live hl)
    · exact he

end ATGPaperIIINativeStateOr
#print axioms ATGPaperIIINativeStateOr.staticFormula_sem
#print axioms ATGPaperIIINativeStateOr.fixedDestTable_sem
#print axioms ATGPaperIIINativeStateOr.destFormula_sem
#print axioms ATGPaperIIINativeStateOr.dest_total_unique
