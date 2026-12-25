import PaperIIINativeShapePreserve

namespace ATGPaperIIINativeInvariant
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge ATGPaperIIINativePlan
open ATGPaperIIINativeFieldFormula ATGPaperIIINativeAllDNF ATGPaperIIINativeWidth ATGPaperIIINativeRawWidth
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover ATGPaperIIINativeFieldExact ATGPaperIIINativeFieldTruth
open ATGPaperIIINativeRailBound ATGPaperIIINativeShapePreserve ATGPaperIIINativeIteration
open ATG.GuardedResourcePrograms hiding pairM
set_option linter.unusedSimpArgs false

def railRead (i x p : E) : P := bit (pairE (twice i) (pairE x p)) 0
def posRead (i x : E) : P := railRead i x zero
def negRead (i x : E) : P := railRead i x one
def shapeHot (i base max v : E) : P :=
  and (le v max) (all max fun j=>iff (posRead i (add base j)) (eq j v))
def shapePair (i x d : E) : P :=
  or (and (eq d zero) (and (PaperI.NativeFormula.not (posRead i x)) (PaperI.NativeFormula.not (posRead i (succ x)))))
    (or (and (eq d one) (and (PaperI.NativeFormula.not (posRead i x)) (posRead i (succ x))))
        (and (eq d (numeral 2)) (and (posRead i x) (PaperI.NativeFormula.not (posRead i (succ x))))))

def rowSize (q n T : E) : E := add (cOut q n T) (mul (numeral 2) (succ T))

def railShape : Formula :=
  let i:=free 0
  let q:=free 1
  let n:=free 2
  let T:=free 3
  (and (existsN (succ q) fun c=>shapeHot i zero (succ q) c)
    (and (existsN (succ n) fun h=>shapeHot i (add q (numeral 2)) (succ n) h)
      (and (all (numeral 2) fun j=>imp (lt j (numeral 2))
        (and (existsN i fun h=>shapeHot i (hCol q n T j zero) T h)
          (all T fun x=>existsN (numeral 2) fun a=>shapePair i (cCol q n T j x) a)))
        (existsN i fun l=>and (shapeHot i (cOut q n T) T l)
          (all T fun j=>imp (le l j) (PaperI.NativeFormula.not (posRead i (add (cOut q n T) (add (succ T) j))))))))) 0

def railComplement : Formula :=
  let i:=free 0
  let R:=rowSize (free 1) (free 2) (free 3)
  (all R fun x=>imp (lt x R) (iff (posRead i x) (PaperI.NativeFormula.not (negRead i x)))) 0

def Invariant : Formula := .and railShape railComplement

def shapeEnv {M : Model} (q n T : M.Num) : NEnv M := fun j=>if j=0 then q else if j=1 then n else T

def PosRow (M : Model) (W : M.Str) (z x : M.Num) : Prop := RowBit M W z (literalKey M x M.zero)
def NegRow (M : Model) (W : M.Str) (z x : M.Num) : Prop := RowBit M W z (literalKey M x M.one)

theorem railShape_sem (M : Model) (q n T i : M.Num) (W : M.Str) :
    Eval M (push i (shapeEnv q n T)) (fun _=>W) railShape ↔
      LocalShape M q n T i (PosRow M W i) := by
  simp only [railShape,shapeHot,shapePair,posRead,railRead,existsN,all,imp,lt,le,eq,iff,bit,zero,one,succ,add,mul,numeral,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,free,Eval,evalTerm,push,
    evalNatTerm_generic,pairE,pairT_model,twice,hCol,cHead,cCell,cCol,cOut,shapeEnv,
    LocalShape,Hot,PairRead,PosRow,RowBit,literalKey,evenM,headCol,headBaseM,cellCol,cellBaseM,outBaseM,outBitCol,
    suc,if_true,if_false,Nat.one_ne_zero,iff_iff_implies_and_implies]
  constructor
  · rintro ⟨⟨c,_,hc,hC⟩,⟨h,_,hh,hH⟩,hwork,⟨l,hli,⟨hl,hL⟩,hOut⟩⟩
    exact ⟨⟨c,hc,hC⟩,⟨h,hh,hH⟩,fun j hj=>hwork j hj.1 hj,⟨l,hli,⟨hl,hL⟩,hOut⟩⟩
  · rintro ⟨⟨c,hc,hC⟩,⟨h,hh,hH⟩,hwork,⟨l,hli,⟨hl,hL⟩,hOut⟩⟩
    exact ⟨⟨c,hc,hc,hC⟩,⟨h,hh,hh,hH⟩,fun j _ hj=>hwork j hj,⟨l,hli,⟨hl,hL⟩,hOut⟩⟩

theorem railComplement_sem (M : Model) (q n T i : M.Num) (W : M.Str) :
    Eval M (push i (shapeEnv q n T)) (fun _=>W) railComplement ↔
      ∀ x,strict M x (rowSizeM M q n T)→(PosRow M W i x ↔ ¬NegRow M W i x) := by
  simp only [railComplement,all,imp,lt,iff,PaperI.NativeFormula.not,
    posRead,negRead,railRead,rowSize,cOut,cCell,cHead,add,mul,succ,one,zero,numeral,free,bit,Eval,evalTerm,push,
    evalNatTerm_generic,pairE,pairT_model,shapeEnv,twice,PosRow,NegRow,RowBit,literalKey,evenM,rowSizeM,outBaseM,
    cellBaseM,headBaseM,suc,if_true,if_false,Nat.one_ne_zero,iff_iff_implies_and_implies]
  exact ⟨fun h j hj=>h j hj.1 hj,fun h j _ hj=>h j hj⟩

theorem invariant_sem (M : Model) (q n T i : M.Num) (W : M.Str) :
    Eval M (push i (shapeEnv q n T)) (fun _=>W) Invariant ↔
      LocalShape M q n T i (PosRow M W i) ∧
      ∀ x,strict M x (rowSizeM M q n T)→(PosRow M W i x ↔ ¬NegRow M W i x) := by
  unfold Invariant
  change (Eval M (push i (shapeEnv q n T)) (fun _=>W) railShape ∧
    Eval M (push i (shapeEnv q n T)) (fun _=>W) railComplement) ↔ _
  rw [railShape_sem,railComplement_sem]

/-- Actual TV0 MCVP chronology at the exact physical row layout. Every
    required row is good, every physical rail complementary, and each
    successive row has the unique actual selected source plan. -/
theorem TV0_native_good_rows (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n T : M.Num) (s : SEnv M) :
    let q:=nv M C.q
    ∃ W : M.Str,
      (∀ i,M.le i T→LocalShape M q n T i (PosRow M W i) ∧
        ∀ x,strict M x (rowSizeM M q n T)→(PosRow M W i x ↔ ¬NegRow M W i x)) ∧
      (∀ f,Well M q n T f→(PosRow M W M.zero (addr M q n T f) ↔ nativeInitTruth M q n T (addr M q n T f))) ∧
      ∀ i,strict M i T→∃ S P,Selected M q n T i (s 0) (PosRow M W i) S ∧
        PlanFor M C n S P ∧ PlanBounds M C n i P ∧
        ∀ f,Well M q n T f→(PosRow M W (suc M i) (addr M q n T f) ↔
          FieldTruth M q n T S P (PosRow M W i) f) := by
  classical
  let BF:=basic_facts M HV s
  let q:=nv M C.q
  let B:=rawWidth M q n T
  let g:=fullWidth M B
  obtain ⟨W,hinit,hnext⟩ := TV0_native_physical_rows M HV hTV C E0 hp n T s
  have hOne : M.le M.one B := by
    rw [← nv_one BF HV s]
    exact le_trans BF HV s _ _ _ (nv_le BF 1 3 (by decide))
      (ATGPaperIIINativeRawWidth.sumM_bound BF HV s _ _ (by simp [B,rawBounds]))
  have oneNe := (oneDistinct BF HV s).1
  have hbase (f : Field M) (hf : Well M q n T f) :
      PosRow M W M.zero (addr M q n T f) ↔ nativeInitTruth M q n T (addr M q n T f) := by
    have H := hinit _ (addr_raw_bound M HV s q n T f hf) M.zero (BF.B9 _)
    simpa [PosRow] using H
  have hbaseComp (x : M.Num) (hx : strict M x (rowSizeM M q n T)) :
      PosRow M W M.zero x ↔ ¬NegRow M W M.zero x := by
    obtain ⟨f,hf,rfl⟩ := field_cover BF HV s q n T x hx
    rw [hbase f hf]
    have H := hinit _ (addr_raw_bound M HV s q n T f hf) M.one (le_refl BF _)
    change (NegRow M W M.zero (addr M q n T f) ↔ _) at H
    rw [H]
    simp [oneNe,q]
  have successor (i : M.Num) (hi : strict M i T)
      (HS : LocalShape M q n T i (PosRow M W i))
      (HC : ∀ x,strict M x (rowSizeM M q n T)→(PosRow M W i x ↔ ¬NegRow M W i x)) :
      ∃ S P,Selected M q n T i (s 0) (PosRow M W i) S ∧
        PlanFor M C n S P ∧ PlanBounds M C n i P ∧
        (∀ f,Well M q n T f→∀ p,M.le p M.one→
          (RowBit M W (suc M i) (literalKey M (addr M q n T f) p) ↔
            (p=M.zero ↔ FieldTruth M q n T S P (PosRow M W i) f))) := by
    obtain ⟨S,hS⟩ := selected_exists BF HV s _ _ _ _ _ _ HS
    have hs := ((selected_dnf M HV s _ _ _ _ _ S _).mp hS).1
    obtain ⟨P,hPb,hP,hPU⟩ := plan_total_unique BF HV s E0 C hp n T i (s 0) S hs
    have rails : ∀ x,strict M x (rowSizeM M q n T)→∀ p,M.le p M.one→
        (RowBit M W i (literalKey M x p) ↔ (PosRow M W i x ↔ p=M.zero)) := by
      intro x hx p hp'
      obtain ⟨k,hk,rfl⟩ := numeral_exhaust BF p 1 (by rwa [nv_one BF HV s])
      have hk':k=0∨k=1 := by omega
      rcases hk' with rfl|rfl
      · simp [PosRow,show nv M 0=M.zero from rfl]
      · rw [nv_one BF HV s]
        change (NegRow M W i x ↔ (PosRow M W i x ↔ M.one=M.zero))
        rw [HC x hx]
        simp [oneNe,q]
    refine ⟨S,P,hS,hP,hPb,?_⟩
    intro f hf p hp'
    let x:=addr M q n T f
    have hx := addr_raw_bound M HV s q n T f hf
    obtain ⟨S',P',hs',hpNext,H⟩ := hnext i hi.1 x hx p hp' (PosRow M W i) HS rails
    have heS := selected_unique BF HV s _ _ _ _ _ _ HS S' S hs' hS
    subst S'
    have heP := hPU P' hpNext
    subst P'
    exact H.trans (field_truth_iff M HV s q n T g p S P (PosRow M W i) (RowBit M W i) f hf hP.2.2.2.2
      (rail_width BF HV s B x p hx (le_trans BF HV s _ _ _ hp' hOne))
      (rails x (field_inside BF HV s q n T f hf) p hp'))
  have allGood : ∀ i,M.le i T→LocalShape M q n T i (PosRow M W i) ∧
      ∀ x,strict M x (rowSizeM M q n T)→(PosRow M W i x ↔ ¬NegRow M W i x) := by
    intro i hi
    apply (invariant_sem M q n T i W).mp
    apply bounded_induction BF HV Invariant (shapeEnv q n T) (fun _=>W) i
    · exact (invariant_sem M q n T M.zero W).mpr ⟨init_shape M HV s q n T _ hbase,hbaseComp⟩
    · intro j hj H
      obtain ⟨HS,HC⟩ := (invariant_sem M q n T j W).mp H
      have hjT := strict_le_trans BF HV s _ _ _ hj hi
      obtain ⟨S,P,hS,hP,hPb,hF⟩ := successor j hjT HS HC
      have hPos (f : Field M) (hf : Well M q n T f) :
          PosRow M W (suc M j) (addr M q n T f) ↔ FieldTruth M q n T S P (PosRow M W j) f := by
        simpa [PosRow] using hF f hf M.zero (BF.B9 _)
      refine (invariant_sem M q n T (suc M j) W).mpr
        ⟨shape_next M HV s C q n T j rfl hjT _ _ S P HS hPb hP hPos,?_⟩
      intro x hx
      obtain ⟨f,hf,rfl⟩ := field_cover BF HV s q n T x hx
      rw [hPos f hf]
      have hn := hF f hf M.one (le_refl BF _)
      change (NegRow M W (suc M j) (addr M q n T f) ↔ _) at hn
      rw [hn]
      simp [oneNe,q]
  refine ⟨W,allGood,hbase,?_⟩
  intro i hi
  obtain ⟨S,P,hS,hP,hPb,hF⟩ := successor i hi (allGood i hi.1).1 (allGood i hi.1).2
  refine ⟨S,P,hS,hP,hPb,?_⟩
  intro f hf
  simpa [PosRow] using hF f hf M.zero (BF.B9 _)

end ATGPaperIIINativeInvariant
#print axioms ATGPaperIIINativeInvariant.railShape_sem
#print axioms ATGPaperIIINativeInvariant.railComplement_sem
#print axioms ATGPaperIIINativeInvariant.invariant_sem
#print axioms ATGPaperIIINativeInvariant.TV0_native_good_rows
