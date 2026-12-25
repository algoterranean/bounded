import PaperIIIGenericScanBlock
import PaperIIINativeOnly

namespace ATGPaperIIIGenericScanGlobal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanBlock ATGPaperIIIModNative

def scanTime (j : E) : E := succ (mul (numeral 24) j)
def scanStride (m : Nat) (r x : E) : E :=
  add (add (add (add (add (numeral (mq m)) (numeral 2))
    (add (mul (numeral 24) x) (numeral 2))) (mul (numeral 2) (succ (scanTime r))))
    (mul (numeral 4) (succ (scanTime r)))) (mul (numeral 2) (succ (scanTime r)))
def scanBase (m : Nat) (j r x : E) : E :=
  add (mul (add (numeral (mq m)) (numeral 2)) (numeral (width (mq m))))
    (mul (scanTime j) (scanStride m r x))
def checkpointGood (m : Nat) : Formula :=
  (existsN (numeral m) fun a=>and (lt a (numeral m))
    (and (bit (add (scanBase m (free 0) (free 1) (free 2)) (mul (numeral 24) a)) 1)
      (bit (add (scanBase m (free 0) (free 1) (free 2)) (add
        (add (numeral (mq m)) (numeral 2)) (scanTime (free 0)))) 1))) 0

def timeM (M : Model) (r : M.Num) := suc M (M.mul (nv M 24) r)
def Checkpoint (M : Model) (m : Nat) (r x j : M.Num) (W : M.Str) (a : Nat) : Prop :=
  stateAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x) (timeM M r)
    W (elapsed M j 0) (nv M (24*a)) ∧
  inputAt M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x) (timeM M r)
    W (elapsed M j 0) (elapsed M j 0)

theorem time_eq (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (j : M.Num) :
    elapsed M j 0=timeM M j := by
  unfold elapsed posM timeM
  exact congrArg (suc M) ((basic_facts M HV s).B3 _)

theorem checkpoint_sem (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat)
    (j r x : M.Num) (E W F : M.Str) :
    Eval M (push j (pairEnv r x)) (strings E W F) (checkpointGood m) ↔
      ∃ a<m,Checkpoint M m r x j W a := by
  let BF := basic_facts M HV (strings E W F)
  simp only [checkpointGood,scanBase,scanStride,scanTime,existsN,lt,bit,PaperI.NativeFormula.and,
    add,mul,succ,one,numeral,free,Eval,evalTerm,push,pairEnv,strings,evalNatTerm_generic,
    Nat.one_ne_zero,if_true,if_false]
  constructor
  · rintro ⟨a,_,ha,hs,hh⟩
    obtain ⟨k,hk,rfl⟩ := numeral_strict_exhaust BF a m ha
    refine ⟨k,hk,?_⟩
    have hmulk : M.mul (numValue M 24) (nv M k)=nv M (24*k) := nv_mul BF 24 k
    rw [hmulk] at hs
    simpa only [Checkpoint,time_eq M HV (strings E W F),stateAt,inputAt,
      baseM,rankSizeM,rowSizeM,headBaseM,timeM] using And.intro hs hh
  · rintro ⟨a,ha,hs,hh⟩
    have ht := nv_strict BF a m ha
    refine ⟨nv M a,ht.1,ht,?_,?_⟩
    · have hmulk : M.mul (numValue M 24) (nv M a)=nv M (24*a) := nv_mul BF 24 a
      rw [hmulk]
      simpa only [stateAt,baseM,rankSizeM,rowSizeM,headBaseM,
        time_eq M HV (strings E W F),timeM] using hs
    · simpa only [inputAt,baseM,rankSizeM,rowSizeM,headBaseM,
        time_eq M HV (strings E W F),timeM] using hh

theorem checkpoint_all (M : Model) (HV : Satisfies M V0.Axiom)
    (m : Nat) (hm : 0<m) (r x : M.Num) (hrx : M.le r x)
    (E W F : M.Str) (hE : FixedBits M E (markedCode m)) (hW : RankBits M W (mq m))
    (V : RowsView M (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x)
      (timeM M r) E W F) :
    ∀ j,M.le j r→∃ a<m,Checkpoint M m r x j W a := by
  let BF := basic_facts M HV (strings E W F)
  intro j hj
  apply (checkpoint_sem M HV m j r x E W F).mp
  apply bounded_induction BF HV (checkpointGood m) (pairEnv r x) (strings E W F) j
  · apply (checkpoint_sem M HV m M.zero r x E W F).mpr
    exact ⟨0,hm,generic_initial_checkpoint M HV m hm r x E W F hE hW V⟩
  · intro t ht hprev
    obtain ⟨a,ha,hs,hh⟩ := (checkpoint_sem M HV m t r x E W F).mp hprev
    have htr := strict_le_trans BF HV (strings E W F) _ _ _ ht hj
    have hn := generic_successor_checkpoint M HV m hm r x t htr hrx E W F hE hW V a ha hs hh
    exact (checkpoint_sem M HV m (suc M t) r x E W F).mpr
      ⟨_,Nat.mod_lt _ hm,hn⟩

end ATGPaperIIIGenericScanGlobal
#print axioms ATGPaperIIIGenericScanGlobal.time_eq
#print axioms ATGPaperIIIGenericScanGlobal.checkpoint_sem
#print axioms ATGPaperIIIGenericScanGlobal.checkpoint_all
