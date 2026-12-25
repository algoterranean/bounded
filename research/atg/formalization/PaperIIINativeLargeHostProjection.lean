import PaperIIINativeShortHostHistory

namespace ATGPaperIIINativeLargeHostProjection
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanRank
open ATGPaperIIIGenericScanHost ATGPaperIIINativeScanFormula ATGPaperIIINativeSelector
open ATGPaperIIINativeSelectorEdge ATGPaperIIINativeInvariant ATGPaperIIINativePackedProject
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000

def rowTransfer (M : Model) (q b ns nl T : M.Num) (Ws : M.Str) (i c : M.Num) : Prop :=
  (strict M c (headBaseM M q ns) ∧ RowRead M q b ns T Ws i c) ∨
  ∃ u,M.le u (rowSizeM M q nl T) ∧ c=M.add (headBaseM M q nl) u ∧
    RowRead M q b ns T Ws i (M.add (headBaseM M q ns) u)

def packedReadE (q b ns T i c : E) : P :=
  bit (add (add (mul (add q (numeral 2)) b) (mul i (rowSize q ns T))) c) 0

def rowTransferP (q b ns nl T i c : E) : P :=
  or (and (lt c (cHead q ns)) (packedReadE q b ns T i c))
     (existsN (rowSize q nl T) fun u=>and (eq c (add (cHead q nl) u))
       (packedReadE q b ns T i (add (cHead q ns) u)))

def largePackedBit (q : Nat) : Formula :=
  let u:=free 0; let ns:=free 1; let nl:=free 2; let T:=free 3
  let size:=rowSize (numeral q) nl T
  let rank:=numeral ((q+2)*width q)
  (or (eq u (add rank (mul (succ T) size)))
    (or (fixedOne (trueIndices (rawRank q)) u)
      (existsN T fun i=>existsN size fun c=>and (lt c size)
        (and (eq u (add rank (add (mul i size) c)))
          (rowTransferP (numeral q) (numeral (width q)) ns nl T i c))))) 0

def largeEnv (ns nl T : M.Num) : NEnv M := fun i=>if i=0 then ns else if i=1 then nl else T

theorem largePackedBit_sem (M : Model) (BF : BasicFacts M) (q : Nat) (ns nl T u : M.Num) (Ws : M.Str) :
    Eval M (push u (largeEnv ns nl T)) (fun _=>Ws) (largePackedBit q) ↔
      u=totalM M q nl T ∨ Eval M (push u (largeEnv ns nl T)) (fun _=>Ws) (fixedOne (trueIndices (rawRank q)) (free 0) 0) ∨
       ∃ i,M.le i T ∧ ∃ c,strict M c (rowSizeM M (nv M q) nl T) ∧
        u=M.add (nv M ((q+2)*width q)) (M.add (M.mul i (rowSizeM M (nv M q) nl T)) c) ∧
        rowTransfer M (nv M q) (nv M (width q)) ns nl T Ws i c := by
  -- Unfold the bounded row relation at its actual binder depths.
  simp only [largePackedBit,rowTransferP,packedReadE,rowTransfer,rowSize,cOut,cCell,cHead,existsN,eq,lt,bit,add,mul,succ,one,numeral,
    free,PaperI.NativeFormula.and,PaperI.NativeFormula.or,Eval,evalTerm,push,largeEnv,evalNatTerm_generic,
    Nat.one_ne_zero,if_true,if_false,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    ATGPaperIIINativeCheckerLive.numValue_nv,totalM,rowSizeM,headBaseM,RankBits,RowRead,baseM,rankSizeM,ATGPaperIIIV0Arith.suc,nv_add BF,nv_mul BF]
  constructor
  · intro h
    rcases h with he|hr|⟨i,hi,c,_,hc,he,hcR⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨i,hi,c,hc,he,hcR⟩)
  · intro h
    rcases h with he|hr|⟨i,hi,c,hc,he,hcR⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨i,hi,c,hc.1,hc,he,hcR⟩)

#print axioms largePackedBit_sem
end ATGPaperIIINativeLargeHostProjection
