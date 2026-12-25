import PaperIIINativeInvariant
import PaperIIIGenericScanHost

namespace ATGPaperIIINativePackedProject
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanStep
open ATGPaperIIIGenericScanHost ATGPaperIIINativeScanFormula ATGPaperIIINativeSelector
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge ATGPaperIIINativeInvariant
open ATGPaperIIINativePhysicalLayout
open ATG.GuardedResourcePrograms hiding pairM
set_option linter.unusedSimpArgs false

def rawRank (q : Nat) := rankWord q (width q) (rankRows q)

theorem rawRank_length (q : Nat) : (rawRank q).length=(q+2)*width q := by
  unfold rawRank rankWord
  let C := listCodec (bitsCodec (width q)) (q+2)
  have hgood := rankWord_good (rankRows_ok q)
  change (C.encode (rankRows q)).length=_
  rw [C.encode_size _ hgood]
  simp [C,listCodec_size,bitsCodec]

def totalM (M : Model) (q : Nat) (n T : M.Num) :=
  M.add (nv M ((q+2)*width q)) (M.mul (suc M T) (rowSizeM M (nv M q) n T))

def packedBit (q : Nat) : Formula :=
  let u:=free 0
  let n:=free 1
  let T:=free 2
  let size:=ATGPaperIIINativeInvariant.rowSize (numeral q) n T
  let rank:=numeral ((q+2)*width q)
  (or (eq u (add rank (mul (succ T) size)))
    (or (fixedOne (trueIndices (rawRank q)) u)
      (existsN T fun i=>existsN size fun c=>and (lt c size)
        (and (eq u (add rank (mul i size |> fun b=>add b c))) (posRead i c))))) 0

theorem rank_size_model (M : Model) (BF : BasicFacts M) (q : Nat) :
    rankSizeM M (nv M q) (nv M (width q))=nv M ((q+2)*width q) := by
  unfold rankSizeM
  rw [nv_add BF,nv_mul BF]

theorem packed_project (M : Model) (HV : Satisfies M V0.Axiom) (q : Nat) (n T : M.Num) (Y : M.Str) :
    ∃ W,M.length W=suc M (totalM M q n T) ∧ M.bit (totalM M q n T) W ∧
      RankBits M W q ∧ ∀ i,M.le i T→∀ c,strict M c (rowSizeM M (nv M q) n T)→
        (RowRead M (nv M q) (nv M (width q)) n T W i c ↔ PosRow M Y i c) := by
  let BF:=basic_facts M HV (fun _=>Y)
  let R:=nv M ((q+2)*width q)
  let L:=rowSizeM M (nv M q) n T
  let N:=totalM M q n T
  obtain ⟨W,hL,H⟩ := comprehension_of_satisfies M HV (packedBit q) (pairEnv n T) (fun _=>Y) (suc M N)
  simp only [packedBit,ATGPaperIIINativeInvariant.rowSize,cOut,cCell,cHead,existsN,eq,lt,bit,add,mul,succ,one,numeral,
    free,PaperI.NativeFormula.and,PaperI.NativeFormula.or,Eval,evalTerm,push,pairEnv,evalNatTerm_generic,
    Nat.one_ne_zero,if_true,if_false,posRead,railRead,pairE,pairT_model,twice] at H
  have hm := (H _ ⟨le_suc BF _ _ (le_refl BF _),neq_suc_self BF _⟩).mpr (Or.inl rfl)
  refine ⟨W,BF.B7 _ _ hL (suc_le_of_strict BF _ _ (BF.L1 _ _ hm)),hm,?_,?_⟩
  · intro i hi j hj
    have hij := rect_bound i j (q+2) (width q) hi hj
    let k:=i*width q+j
    have hlt : strict M (nv M k) R := nv_strict BF _ _ hij
    have hN : M.le R (suc M N) := le_suc BF _ _ (BF.B8 _ _)
    have h := H (nv M k) (strict_le_trans BF HV (fun _=>Y) _ _ _ hlt hN)
    have hRank : M.bit (nv M k) W ↔ bitAt (rawRank q) k := by
      constructor
      · intro hb
        rcases h.mp hb with he|hr|⟨t,ht,c,_,hc,he,_⟩
        · exact False.elim (hlt.2 (BF.B7 _ _ hlt.1 (he.symm ▸ BF.B8 _ _)))
        · rw [fixedOne_model] at hr
          obtain ⟨a,ha,he⟩ := hr
          have ea := (numeral_eq BF _ _).mp he
          subst a
          simpa [trueIndices,bitAt,rawRank_length,hij,k] using ha
        · exact False.elim (hlt.2 (BF.B7 _ _ hlt.1 (he.symm ▸ BF.B8 _ _)))
      · intro hb
        apply h.mpr; right; left
        rw [fixedOne_model]
        exact ⟨k,by simpa [trueIndices,bitAt,rawRank_length,hij,k] using hb,rfl⟩
    have hw := rankWord_bit (rankRows_ok q) (show i≤q+1 by omega) hj
    have he : (rankRows q).getD i []=beBits (width q) i := by
      simp [rankRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
    exact hRank.trans (by unfold rawRank bitAt; rw [hw,he])
  · intro i hi c hc
    unfold RowRead baseM
    rw [rank_size_model M BF q,add_assoc BF HV (fun _=>Y)]
    let u := M.add R (M.add (M.mul i L) c)
    have hWithin := add_strict_left BF HV (fun _=>Y) _ _ R (rect_inside_general BF HV (fun _=>Y) _ _ _ _ hi hc)
    have h := H u (strict_le_trans BF HV (fun _=>Y) _ _ _ hWithin (le_suc BF _ _ (le_refl BF _)))
    constructor
    · intro hb
      rcases h.mp hb with he|hr|⟨i',hi',c',_,hc',he,hBit⟩
      · exact False.elim (hWithin.2 he)
      · rw [fixedOne_model] at hr
        obtain ⟨k,hk,he⟩ := hr
        have hk' : k<(q+2)*width q := by
          unfold trueIndices at hk
          rw [List.mem_filter,List.mem_range,rawRank_length] at hk
          exact hk.1
        have hkM := nv_strict BF k _ hk'
        exact False.elim (hkM.2 (BF.B7 _ _ hkM.1 (he ▸ BF.B8 _ _)))
      · obtain ⟨ei,ec⟩ := rect_unique_general BF HV (fun _=>Y) _ _ _ _ L hc hc'
          (add_cancel_left BF HV (fun _=>Y) _ _ _ he)
        subst i' c'; exact hBit
    · intro hb
      exact h.mpr (Or.inr (Or.inr ⟨i,hi,c,hc.1,hc,rfl,hb⟩))

end ATGPaperIIINativePackedProject

namespace ATGPaperIIINativePackedProject
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIGenericScanRows
open ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector ATGPaperIIINativePhysicalLayout
open ATGPaperIIINativeInvariant ATGPaperIIINativeIteration ATGPaperIIINativePlan ATGPaperIIINativeFieldExact

/-- Actual packed native witness, not merely a proposed abstract row
    circuit: every supplied physical row is obtained by bounded
    comprehension from the one checked MCVP history. -/
theorem TV0_native_packed_rows (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n T : M.Num) (s : SEnv M) :
    let q:=nv M C.q
    let b:=nv M (width C.q)
    ∃ Y W,M.length W=suc M (totalM M C.q n T) ∧
      M.bit (totalM M C.q n T) W ∧ RankBits M W C.q ∧
      (∀ i,M.le i T→∀ c,strict M c (rowSizeM M q n T)→
        (RowRead M q b n T W i c ↔ PosRow M Y i c)) ∧
      (∀ i,M.le i T→LocalShape M q n T i (PosRow M Y i)) ∧
      (∀ f,Well M q n T f→(RowRead M q b n T W M.zero (addr M q n T f) ↔
        nativeInitTruth M q n T (addr M q n T f))) ∧
      ∀ i,strict M i T→∃ S P,Selected M q n T i (s 0) (PosRow M Y i) S ∧
        PlanFor M C n S P ∧ PlanBounds M C n i P ∧
        ∀ f,Well M q n T f→(RowRead M q b n T W (suc M i) (addr M q n T f) ↔
          FieldTruth M q n T S P (PosRow M Y i) f) := by
  let BF:=basic_facts M HV s
  obtain ⟨Y,hGood,hInit,hStep⟩ := TV0_native_good_rows M HV hTV C E0 hp n T s
  obtain ⟨W,hL,hMark,hRank,hRow⟩ := packed_project M HV C.q n T Y
  refine ⟨Y,W,hL,hMark,hRank,hRow,fun i hi=>(hGood i hi).1,?_,?_⟩
  · intro f hf
    exact (hRow _ (BF.B9 _) _ (field_inside BF HV s _ _ _ f hf)).trans (hInit f hf)
  · intro i hi
    obtain ⟨S,P,hS,hP,hB,hF⟩ := hStep i hi
    refine ⟨S,P,hS,hP,hB,?_⟩
    intro f hf
    exact (hRow _ (suc_le_of_strict BF _ _ hi) _ (field_inside BF HV s _ _ _ f hf)).trans (hF f hf)

end ATGPaperIIINativePackedProject
#print axioms ATGPaperIIINativePackedProject.rawRank_length
#print axioms ATGPaperIIINativePackedProject.rank_size_model
#print axioms ATGPaperIIINativePackedProject.packed_project
#print axioms ATGPaperIIINativePackedProject.TV0_native_packed_rows
