import PaperIIIGenericScanGlobal

namespace ATGPaperIIIGenericScanResidue
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanBlock ATGPaperIIIModNative ATGPaperIIIGenericScanGlobal

def residueBit (m : Nat) : Formula :=
  let u:=free 0
  let r:=free 1
  let x:=free 2
  (or (eq u (mul (succ r) (numeral m)))
    (existsN r fun j=>existsN (numeral m) fun a=>and (lt a (numeral m))
      (and (eq u (add (mul j (numeral m)) a))
        (bit (add (scanBase m j r x) (mul (numeral 24) a)) 1)))) 0

theorem residue_project (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat)
    (r x : M.Num) (E W F : M.Str) :
    ∃ Z,M.length Z=suc M (area M r m) ∧ M.bit (area M r m) Z ∧
      ∀ j,M.le j r→∀ a<m,(M.bit (index M j m a) Z ↔
        stateAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
          (timeM M r) W (elapsed M j 0) (nv M (24*a))) := by
  let BF := basic_facts M HV (strings E W F)
  obtain ⟨Z,hL,hbit⟩ := comprehension_of_satisfies M HV (residueBit m)
    (pairEnv r x) (strings E W F) (suc M (area M r m))
  simp only [residueBit,scanBase,scanStride,scanTime,existsN,eq,lt,bit,PaperI.NativeFormula.and,
    PaperI.NativeFormula.or,add,mul,succ,one,numeral,free,Eval,evalTerm,push,pairEnv,strings,
    evalNatTerm_generic,Nat.one_ne_zero,if_true,if_false] at hbit
  have hm := (hbit _ ⟨le_suc BF _ _ (le_refl BF _),neq_suc_self BF _⟩).mpr (Or.inl rfl)
  refine ⟨Z,BF.B7 _ _ hL (suc_le_of_strict BF _ _ (BF.L1 _ _ hm)),hm,?_⟩
  intro j hj a ha
  have hA := nv_strict BF a m ha
  have hins := rect_inside BF HV (strings E W F) j r (nv M a) m hj hA
  have H := hbit (index M j m a)
    (strict_le_trans BF HV (strings E W F) _ _ _ hins (le_suc BF _ _ (le_refl BF _)))
  constructor
  · intro hb
    rcases H.mp hb with he|⟨j',hj',b,_,hb',he,hrow⟩
    · exact False.elim (hins.2 he)
    · obtain ⟨heJ,heA⟩ := rect_unique BF HV (strings E W F) j j' (nv M a) b m hA hb' he
      subst j'; subst b
      have hmulk : M.mul (numValue M 24) (nv M a)=nv M (24*a) := nv_mul BF 24 a
      rw [hmulk] at hrow
      simpa only [stateAt,baseM,rankSizeM,rowSizeM,headBaseM,
        time_eq M HV (strings E W F),timeM] using hrow
  · intro hs
    apply H.mpr
    right
    refine ⟨j,hj,nv M a,hA.1,hA,rfl,?_⟩
    have hmulk : M.mul (numValue M 24) (nv M a)=nv M (24*a) := nv_mul BF 24 a
    rw [hmulk]
    simpa only [stateAt,baseM,rankSizeM,rowSizeM,headBaseM,
      time_eq M HV (strings E W F),timeM] using hs

theorem checkpoint_unique_state (M : Model) (HV : Satisfies M V0.Axiom)
    (m : Nat) (r x j : M.Num) (hj : M.le j r) (E W F : M.Str)
    (V : RowsView M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (timeM M r) E W F)
    (a b : Nat) (ha : a<m) (hb : b<m)
    (hA : stateAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
        (timeM M r) W (elapsed M j 0) (nv M (24*a)))
    (hB : stateAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
        (timeM M r) W (elapsed M j 0) (nv M (24*b))) : a=b := by
  let BF := basic_facts M HV (strings E W F)
  have ht : M.le (elapsed M j 0) (timeM M r) := by
    rw [time_eq M HV (strings E W F)]
    exact suc_le_suc BF _ _ (mul_mono_left BF HV (strings E W F) _ _ _ hj)
  obtain ⟨c,hc,H⟩ := V.stateHot _ ht
  have ha' : M.le (nv M (24*a)) (suc M (nv M (mq m))) := nv_le BF (24*a) (mq m+1) (by unfold mq; omega)
  have hb' : M.le (nv M (24*b)) (suc M (nv M (mq m))) := nv_le BF (24*b) (mq m+1) (by unfold mq; omega)
  have he := ((H _ ha').mp hA).trans ((H _ hb').mp hB).symm
  have he' := (numeral_eq BF _ _).mp he
  omega

theorem scan_residue_exists (M : Model) (HV : Satisfies M V0.Axiom)
    (m : Nat) (hm : 0<m) (r x : M.Num) (hrx : M.le r x)
    (E W F X : M.Str) (hE : FixedBits M E (markedCode m)) (hW : RankBits M W (mq m))
    (V : RowsView M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (timeM M r) E W F)
    (sensor : ∀ j,strict M j r→(M.bit (posM M j 5) F ↔ M.bit j X)) :
    ∃ Z,ModSem M m r X Z := by
  classical
  let BF := basic_facts M HV (strings E W F)
  have all := checkpoint_all M HV m hm r x hrx E W F hE hW V
  obtain ⟨Z,hL,hmark,H⟩ := residue_project M HV m r x E W F
  have init := generic_initial_checkpoint M HV m hm r x E W F hE hW V
  refine ⟨Z,hL,hmark,(H _ (BF.B9 _) 0 hm).mpr init.1,?_,?_⟩
  · intro j hj
    obtain ⟨a,ha,hs,hh⟩ := all j hj
    refine ⟨a,ha,?_⟩
    intro z hz
    rw [H j hj z hz]
    exact ⟨fun hz'=>checkpoint_unique_state M HV m r x j hj E W F V a z ha hz hs hz',
      fun he=>he ▸ hs⟩
  · intro j hj a ha b hb hZa hZb
    obtain ⟨c,hc,hs,hh⟩ := all j hj.1
    have hA := (H j hj.1 a ha).mp hZa
    have he := checkpoint_unique_state M HV m r x j hj.1 E W F V a c ha hc hA hs
    subst c
    have hnext := generic_successor_checkpoint M HV m hm r x j hj hrx E W F hE hW V a ha hA hh
    have hj' := suc_le_of_strict BF _ _ hj
    have hB := (H _ hj' b hb).mp hZb
    have he' := checkpoint_unique_state M HV m r x _ hj' E W F V b _ hb (Nat.mod_lt _ hm) hB hnext.1
    constructor
    · intro hX
      have hd : readBit M F (posM M j 5)=true := by simp [readBit,(sensor j hj).mpr hX]
      simpa [hd] using he'
    · intro hX
      have hd : readBit M F (posM M j 5)=false := by simpa [readBit] using fun h=>(hX ((sensor j hj).mp h))
      simpa [hd,Nat.mod_eq_of_lt ha] using he'

end ATGPaperIIIGenericScanResidue
#print axioms ATGPaperIIIGenericScanResidue.residue_project
#print axioms ATGPaperIIIGenericScanResidue.checkpoint_unique_state
#print axioms ATGPaperIIIGenericScanResidue.scan_residue_exists
