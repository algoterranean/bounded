import PaperIISourceSectorResetRun

/-! Actual consecutive reset over all five physical sectors. Data survive
unchanged in the two generated immutable input tracks;
old source work sectors 0/1 and consumed output sector 4 are erased. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTablesClear
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMClockSplice (Good)
open PCMCutoff (iter iter_add)
open PCMFiveSector (offset Packed adjacent)
open SourceSectorReset (pass pass_sector pass_preserve_sector)
def reset (A:List Nat) (b L:Nat) : Nat→List Nat
  | 0=>A
  | n+1=>pass ((n<2∨n=4)) (reset A b L n) (offset b L n) (L+1)
def heads (H:Nat→Nat) (n i:Nat):Nat:=if i<n then 0 else H i
def vals (D:Nat→Nat→Nat) (n i j:Nat):Nat:=if i<n∧(i<2∨i=4) then 0 else D i j

theorem separated (b L i j:Nat) (h:i≠j) :
    stop (offset b L i) L≤offset b L j ∨ stop (offset b L j) L≤offset b L i := by
  rw [adjacent,adjacent]
  by_cases hh:i<j
  · left
    unfold offset
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · right
    unfold offset
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem packed_reset (A:List Nat) (b L:Nat) (H:Nat→Nat) (D:Nat→Nat→Nat)
    (pack:Packed A b L H D) (n:Nat) (hn:n≤5) :
    Packed (reset A b L n) b L (heads H n) (vals D n) := by
  induction n with
  | zero=>simpa [reset,heads,vals] using pack
  | succ n ih=>
    have P:=ih (by omega)
    intro i hi
    by_cases he:i=n
    · subst i
      have hS:=P n (by omega)
      have h:=pass_sector ((n<2∨n=4)) _ _ _ _ _ hS
      have hEq : vals D (n+1) n=(fun j=>if (n<2∨n=4) then 0 else D n j) := by
        funext j
        unfold vals
        simp [show n<n+1 by omega]
      rw [hEq]
      simpa [reset,heads,vals,show n<n+1 by omega,show ¬n<n by omega] using h
    · have hS:=P i hi
      have h:=pass_preserve_sector ((n<2∨n=4)) _ _ _ _ _ _ _ hS (separated b L n i (Ne.symm he))
      have hif:(i<n+1)=(i<n):=propext ⟨by omega,by omega⟩
      have hEq : vals D (n+1) i=vals D n i := by
        funext j
        unfold vals
        by_cases ht:i<n
        · simp [ht,show i<n+1 by omega]
        · simp [ht,show ¬i<n+1 by omega]
      rw [hEq]
      by_cases ht:i<n
      · simpa [reset,heads,ht,show i<n+1 by omega] using h
      · simpa [reset,heads,ht,show ¬i<n+1 by omega] using h

def action (s a w:Nat) : Action :=
  shifted (6*(s/6)) (SourceSectorReset.action ((s/6<2∨s/6=4)) (s%6) a w)

structure At (P:Spec) (o:Nat) : Prop where
  room:o+30≤P.q
  rules:∀ s a w,s<30→a<4→w<3→P.action (o+s) a w=shifted o (action s a w)

theorem at_sector (P:Spec) (o:Nat) (R:At P o) (i:Nat) (hi:i<5) :
    SourceSectorResetRun.At P (o+6*i) ((i<2∨i=4)) := by
  refine ⟨by have:=R.room;omega,?_⟩
  intro s a w hs ha hw
  rw [show o+6*i+s=o+(6*i+s) by omega,R.rules _ _ _ (by omega) ha hw]
  have hh:(6*i+s)/6=i:=by omega
  have hz:(6*i+s)%6=s:=by omega
  simp [action,shifted,hh,hz,Nat.add_assoc]

theorem forward (P:Spec) (o:Nat) (R:At P o)
    (F:Word) (T x b L n:Nat) (A:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat)
    (pack:Packed A b L H D) (hn:n≤5) (hx:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T o x b A) (n*(2*L+5))=
      cfg T (o+6*n) x (offset b L n) (reset A b L n) := by
  induction n with
  | zero=>simp [iter,offset,reset]
  | succ n ih=>
    rw [Nat.succ_mul,iter_add,ih (by omega)]
    have Hn:=packed_reset A b L H D pack n (by omega) n (by omega)
    have hr:=SourceSectorResetRun.sector_run P (o+6*n) ((n<2∨n=4)) (at_sector P o R n (by omega))
        F T x (offset b L n) L _ _ _ Hn hx
    rw [adjacent] at hr
    simpa [reset,Nat.mul_add,Nat.add_assoc] using hr

def resetSpec : Spec where
  q:=51
  action s a w:=
    if s<30 then action s a w
    else if s<50 then shifted 30 (PCMLinkPasses.backAction (s-30) w)
    else ⟨51,1,w,1⟩
  pos:=by decide
  legal:=by
    intro s a w hs ha hw
    dsimp
    split
    · rename_i h
      obtain ⟨hd,hi,hwr,hm⟩:=(SourceSectorReset.spec ((s/6<2∨s/6=4))).legal (s%6) a w (by simp [SourceSectorReset.spec];omega) ha hw
      change (SourceSectorReset.action ((s/6<2∨s/6=4)) (s%6) a w).dest≤7 at hd
      simp only [SourceSectorReset.spec] at hi hwr hm
      refine ⟨?_,hi,hwr,hm⟩
      change 6*(s/6)+(SourceSectorReset.action (decide (s/6<2∨s/6=4)) (s%6) a w).dest≤52
      omega
    · rename_i h
      split
      · rename_i h'
        unfold PCMLinkPasses.backAction
        split
        · simp [shifted,hw];omega
        · have hh:(s-30)%4<3:=by omega
          have hc:(s-30)%4=0∨(s-30)%4=1∨(s-30)%4=2:=by omega
          rcases hc with h0|h0|h0 <;> simp [shifted,h0,PCMBackSector.backward,hw] <;> (try split) <;> (try simp [hw]) <;> omega
      · simp [hw]

theorem reset_at : At resetSpec 0 := by
  refine ⟨by decide,?_⟩
  intro s a w hs ha hw
  simp [resetSpec,hs,shifted]
theorem back_at : PCMLinkPasses.BackPass resetSpec 30 := by
  refine ⟨by decide,?_⟩
  intro s a w hs ha hw
  simp [resetSpec,show ¬30+s<30 by omega,show 30+s<50 by omega]

theorem complete (F:Word) (T x b L:Nat) (A:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat)
    (pack:Packed A b L H D) (hx:x≤F.length+1) :
    let B:=reset A b L 5
    iter (step .decision (some (code resetSpec)) F) (cfg T 0 x b A) (20*L+56)=
      cfg T 51 x b B ∧ Packed B b L (fun _=>0) (fun i j=>if (i<2∨i=4) then 0 else D i j) := by
  intro B
  have h0:=forward resetSpec 0 reset_at F T x b L 5 A H D pack (by decide) hx
  have hp:=packed_reset A b L H D pack 5 (by decide)
  have h1:=PCMLinkPasses.backAll resetSpec 30 back_at F T x b L 5 B _ _ hp (by decide) hx
  have hG:Good B:=(hp 0 (by decide)).good
  have h2:=step_live resetSpec F T 50 x b B (by decide) (PCMClockSplice.read_good _ _ hG)
  simp [resetSpec,moveInput,moveHead,Nat.min_eq_right hx] at h2
  constructor
  · rw [show 20*L+56=(5*(2*L+5)+5*(2*L+6))+1 by omega,iter,iter_add]
    simp only [Nat.zero_add,Nat.reduceMul] at h0
    rw [h0,h1]
    simpa [offset,B] using h2
  · intro i hi
    have h:=hp i hi
    have hEq:vals D 5 i=(fun j=>if (i<2∨i=4) then 0 else D i j) := by funext j; simp [vals,hi]
    rw [hEq] at h
    simpa [heads,hi,B] using h
#print axioms separated
#print axioms packed_reset
#print axioms at_sector
#print axioms forward
#print axioms reset_at
#print axioms back_at
#print axioms complete
end ATG.PaperII.PCMTablesClear
