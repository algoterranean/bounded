import PaperIIIMCVPNandRows

namespace ATGPaperIIIMCVPNandLiteral
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open PaperI.NativeFormula ATG.GuardedResourcePrograms ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFWires ATGPaperIIIMCVPDNFIteration ATGPaperIIIMCVPNand ATGPaperIIIMCVPNandRows
set_option linter.unusedSimpArgs false

/-- Free params w=0,r=1; strings L=0,R=1. A layer z<=r has
    exactly one left and right incoming wire per gate j<w. -/
def literalWiring : Formula :=
  let w:=free 0
  let r:=free 1
  (all r fun z=>all w fun j=>imp (lt j w)
    (and
      (existsN w fun a=>and (lt a w) (all w fun u=>imp (lt u w)
        (iff (bit (NANDAddr z j u) 0) (eq u a))))
      (existsN w fun b=>and (lt b w) (all w fun u=>imp (lt u w)
        (iff (bit (NANDAddr z j u) 1) (eq u b)))))) 0

def modelNEnv {M : Model} (w r : M.Num) : NEnv M :=
  fun i=>if i=0 then nandWidth M w else if i=1 then r else w

theorem literalWiring_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s literalWiring ↔ Wiring M (modelNEnv (n 0) (n 1)) s := by
  simp only [literalWiring,all,existsN,imp,lt,iff,eq,bit,PaperI.NativeFormula.and,
    NANDAddr,pairE,free,Eval,evalTerm,push,pairT_model,Wiring,Wire,modelNEnv,
    Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,if_true,if_false]
  constructor
  · intro H z hz j hj
    obtain ⟨⟨a,_,ha,hA⟩,⟨b,_,hb,hB⟩⟩ := H z hz j hj.1 hj
    exact ⟨⟨a,ha,fun u hu=>⟨(hA u hu.1 hu).1,(hA u hu.1 hu).2⟩⟩,
      ⟨b,hb,fun u hu=>⟨(hB u hu.1 hu).1,(hB u hu.1 hu).2⟩⟩⟩
  · intro H z hz j _ hj
    obtain ⟨⟨a,ha,hA⟩,⟨b,hb,hB⟩⟩ := H z hz j hj
    exact ⟨⟨a,ha.1,ha,fun u _ hu=>⟨(hA u hu).mp,(hA u hu).mpr⟩⟩,
      ⟨b,hb.1,hb,fun u _ hu=>⟨(hB u hu).mp,(hB u hu).mpr⟩⟩⟩

/-- Output table Z=0; wire tables L=1,R=2 and initial word X=3. -/
def literalNandTrace : Formula :=
  let w:=free 0
  let r:=free 1
  (and (eq (len 0) (succ (pairE (succ r) w)))
    (and (bit (pairE (succ r) w) 0)
      (and (all w fun j=>imp (lt j w)
        (iff (bit (pairE zero j) 0) (bit j 3)))
        (all r fun z=>all w fun j=>imp (lt j w)
          (all w fun a=>imp (lt a w) (all w fun b=>imp (lt b w)
            (imp (and (bit (NANDAddr z j a) 1) (bit (NANDAddr z j b) 2))
              (iff (bit (pairE (succ z) j) 0)
                (PaperI.NativeFormula.not (and (bit (pairE z a) 0) (bit (pairE z b) 0))))))))))) 0

def nandTraceGrant : FullFormula :=
  .implies (.bounded literalWiring) (.someS (.bounded literalNandTrace))

def projectBit : Formula :=
  let k:=free 0
  let w:=free 1
  let r:=free 2
  (or (eq k (pairE (succ r) w))
    (existsN (succ r) fun z=>existsN w fun j=>and (lt j w)
      (and (eq k (pairE z j)) (bit (pairE (twice z) (rail j 0)) 0)))) 0

theorem marked_project (M : Model) (HV : Satisfies M V0.Axiom)
    (w r : M.Num) (Y : M.Str) :
    ∃ Z,M.length Z=suc M (pairM M (suc M r) w) ∧ M.bit (pairM M (suc M r) w) Z ∧
      ∀ z,M.le z (suc M r)→∀ j,strict M j w→
        (M.bit (pairM M z j) Z ↔ Pos M Y z j) := by
  let F := basic_facts M HV (fun _=>Y)
  let B:=suc M (pairM M (suc M r) w)
  obtain ⟨Z,hL,H⟩ := comprehension_of_satisfies M HV projectBit (pairEnv w r) (fun _=>Y) B
  simp only [projectBit,existsN,eq,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    pairE,twice,rail,free,mul,succ,one,numeral,Eval,evalTerm,push,pairT_model,evalNatTerm_generic,pairEnv] at H
  have mark := (H _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  refine ⟨Z,F.B7 _ _ hL (suc_le_of_strict F _ _ (F.L1 _ _ mark)),mark,?_⟩
  intro z hz j hj
  have hB := (F.B11 _ _).mp (pairM_mono F HV (fun _=>Y) _ _ _ _ hz hj.1)
  rw [H _ hB]
  constructor
  · rintro (he|⟨z',_,j',_,hj',he,hY⟩)
    · exact False.elim (hj.2 (pairM_injective F HV (fun _=>Y) _ _ _ _ he).2)
    · obtain ⟨e1,e2⟩ := pairM_injective F HV (fun _=>Y) _ _ _ _ he
      subst z' j'; exact hY
  · intro h
    exact Or.inr ⟨z,hz,j,hj.1,hj,rfl,h⟩

theorem TV0_implies_literal_nand (M : Model) (HV : Satisfies M V0.Axiom)
    (hTV : Satisfies M TV0Axiom) (n : NEnv M) (s : SEnv M) :
    Holds M n s nandTraceGrant := by
  intro hW
  let F := basic_facts M HV s
  let n' := modelNEnv (n 0) (n 1)
  have hw := (literalWiring_sem M n s).mp hW
  obtain ⟨Y,hI,_,hstep⟩ := actual_nand_iteration M HV hTV n' s rfl hw
  obtain ⟨Z,hL,hmark,H⟩ := marked_project M HV (n 0) (n 1) Y
  refine ⟨Z,?_⟩
  simp only [literalNandTrace,PaperI.NativeFormula.and,eq,len,succ,one,pairE,bit,all,imp,lt,iff,zero,
    NANDAddr,PaperI.NativeFormula.not,free,Eval,evalTerm,push,pairT_model]
  refine ⟨hL,hmark,?_,?_⟩
  · intro j _ hj
    change (M.bit (pairM M M.zero j) Z → M.bit j (s 2)) ∧ (M.bit j (s 2) → M.bit (pairM M M.zero j) Z)
    rw [H _ (F.B9 _) j hj]
    exact ⟨(hI j hj).mp,(hI j hj).mpr⟩
  · intro z hz j _ hj a _ ha b _ hb hW
    have hh := hstep z hz j hj a b ha hb hW.1 hW.2
    change (M.bit (pairM M (suc M z) j) Z → ¬(M.bit (pairM M z a) Z ∧ M.bit (pairM M z b) Z)) ∧ (¬(M.bit (pairM M z a) Z ∧ M.bit (pairM M z b) Z) → M.bit (pairM M (suc M z) j) Z)
    rw [H _ (suc_le_suc F _ _ hz) j hj,H _ (le_suc F _ _ hz) a ha,
      H _ (le_suc F _ _ hz) b hb]
    exact ⟨hh.mp,hh.mpr⟩

end ATGPaperIIIMCVPNandLiteral
#print axioms ATGPaperIIIMCVPNandLiteral.literalWiring_sem
#print axioms ATGPaperIIIMCVPNandLiteral.marked_project
#print axioms ATGPaperIIIMCVPNandLiteral.TV0_implies_literal_nand
