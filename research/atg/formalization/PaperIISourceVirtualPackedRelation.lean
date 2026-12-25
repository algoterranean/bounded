import PaperIISourceVirtualWhole
/-! Arbitrary supplied five-sector virtual state: exact genuine native
row relation, not restricted to the all-blank initial configuration.
Needed for feeding an actual prior source's word into the next
source. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceVirtualPackedRelation
open PaperI.Native
open ATG.PaperII.PCMSourceSimulator (Source rowId sourceRow writes)
open ATG.PaperII.PCMFiveSector (Packed scanValue)
open ATG.PaperII.PCMFiveWrites (heads vals)
open ATG.PaperII.PCMSimulatedPrefix (H D cell_update packed_congr)
open ATG.PaperII.PCMClockSplice (Good read_good)
open ATG.PaperII.SourceVirtualInput
abbrev Bits := PaperI.Native.Bits

/-- Exact source row and table writes for any physically supplied
configuration; no assumption that its tape data were initially zero. -/
theorem arbitrary_relation (P:Source) (F:Bits) (L s x k l m n p:Nat) (A B C E G:List Nat)
    (hs:s<P.q) (hk:k≤L) (hl:l≤L) (hm:m≤L) (hn:n≤L) (hp:p≤L)
    (hAl:A.length=L+1) (hBl:B.length=L+1) (hCl:C.length=L+1) (hEl:E.length=L+1) (hGl:G.length=L+1)
    (hA:Good A) (hB:Good B) (hC:Good C) (hE:Good E) (hG:Good G) :
    let c:=ATG.PaperII.PCMDecisionFull.cfg s x k l m n p A B C E G
    let c':=step .decision (some (ATG.PaperII.PCMDecisionFull.code P)) F c
    let r:=rowId s (inputSymbol F x) (scanValue (H c) (D c) 5)
    let W:=writes P r
    c'.state=(sourceRow P r).dest ∧ c'.inputHead=moveInput F.length x (sourceRow P r).inputMove ∧
      (∀ i<5,H c' i=heads W (H c) 5 i) ∧
      (∀ i<5,∀ j≤L,D c' i j=vals W (H c) (D c) 5 i j) := by
  intro c c' r W
  have hrd:∀ i<5,D c i (H c i)<3:=by
    intro i hi
    have hc:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl
    · exact read_good _ _ hA
    · exact read_good _ _ hB
    · exact read_good _ _ hC
    · exact read_good _ _ hE
    · exact read_good _ _ hG
  have hscan : ∀ i≤5,scanValue (H c) (D c) i<3^i := by
    intro i hi
    induction i with
    | zero=>simp [scanValue]
    | succ i ih=>
      rw [scanValue,Nat.pow_succ]
      have hd:=hrd i (by omega)
      have h':=ih (by omega)
      omega
  have hscan5:=hscan 5 (by decide)
  have hr0:r<972*P.q:=by
    dsimp [r,rowId]
    have ha:=inputSymbol_bound F x
    omega
  let a:=P.action s (inputSymbol F x) (A.getD k 0) (B.getD l 0) (C.getD m 0) (E.getD n 0) (G.getD p 0)
  have hrow:sourceRow P r=a:=ATG.PaperII.PCMSourceSimulator.source_row_exact P F s x (H c) (D c) hscan5 hrd
  have he':c'=ATG.PaperII.PCMDecisionFull.cfg a.dest (moveInput F.length x a.inputMove)
      (moveHead k a.move1) (moveHead l a.move2) (moveHead m a.move3) (moveHead n a.move4) (moveHead p a.move5)
      (A.set k a.write1) (B.set l a.write2) (C.set m a.write3) (E.set n a.write4) (G.set p a.write5) :=
    ATG.PaperII.PCMDecisionFull.step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
      (read_good _ _ hA) (read_good _ _ hB) (read_good _ _ hC) (read_good _ _ hE) (read_good _ _ hG)
  refine ⟨by rw [he',hrow];rfl,by rw [he',hrow];rfl,?_,?_⟩
  · intro i hi
    rw [he']
    have hc:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp [c,H,ATG.PaperII.PCMDecisionFull.cfg,heads,W,writes,hr0,hrow]
  · intro i hi j hj
    rw [he']
    have hc:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl <;>
      simp only [c,D,H,ATG.PaperII.PCMDecisionFull.cfg,vals,W,writes,if_pos hr0,hrow,List.getD_cons_zero,List.getD_cons_succ] <;>
      simp only [show 0<5 by decide,show 1<5 by decide,show 2<5 by decide,show 3<5 by decide,show 4<5 by decide,
        if_true,if_false,show ¬1=0 by decide,show ¬2=0 by decide,show ¬2=1 by decide,show ¬3=0 by decide,
        show ¬3=1 by decide,show ¬3=2 by decide,show ¬4=0 by decide,show ¬4=1 by decide,show ¬4=2 by decide,show ¬4=3 by decide] <;>
      apply cell_update <;> omega

#print axioms arbitrary_relation
end ATG.PaperII.SourceVirtualPackedRelation
