import PaperIIPCMTablesIterationReady
/-! Exact physical return from an intermediate packed boundary, not only
the fifth boundary used by the previous full reset. A fixed number of
actual backward sector sweeps preserves every data cell and both virtual
heads. Used to return from output sector four and unary-input sector two
to the physical origin. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTablesBackMany
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMFiveSector (Packed offset adjacent)
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
def spec (n:Nat):Spec where
  q:=4*n+1
  action s _ w:=if s<4*n then PCMLinkPasses.backAction s w else ⟨4*n+1,1,w,1⟩
  pos:=by omega
  legal:=by
    intro s a w hs ha hw
    split
    · rename_i h
      unfold PCMLinkPasses.backAction
      split
      · simp [shifted,hw];omega
      · have hh:s%4<3:=by omega
        have hc:s%4=0∨s%4=1∨s%4=2:=by omega
        rcases hc with h0|h0|h0 <;> simp [shifted,h0,PCMBackSector.backward,hw] <;>
          (try split) <;> (try simp [hw]) <;> omega
    · simp [hw]
theorem back_at (n i:Nat) (hi:i<n) : PCMBackSector.BackAt (spec n) (4*i) := by
  refine ⟨by simp [spec];omega,?_⟩
  intro p a z hp ha hz
  have h1:(4*i+p)%4=p:=by omega
  have h2:(4*i+p)/4=i:=by omega
  simp [spec,PCMLinkPasses.backAction,shifted,h1,h2,show p≠3 by omega,show 4*i+p<4*n by omega]

theorem dispatch (n i:Nat) (hi:i<n) (X:Word) (T x k:Nat) (A:List Nat)
    (hx:x≤X.length+1) (gA:Good A) :
    step .decision (some (code (spec n))) X (cfg T (4*i+3) x k A)=cfg T (4*(i+1)) x k A := by
  have hs:4*i+3<(spec n).q:=by simp [spec];omega
  rw [step_live _ _ _ _ _ _ _ hs (read_good _ _ gA)]
  have h1:(4*i+3)%4=3:=by omega
  have h2:(4*i+3)/4=i:=by omega
  simp [spec,PCMLinkPasses.backAction,h1,h2,show 4*i+3<4*n by omega,moveInput,moveHead,hx]

theorem backPrefix (n:Nat) (X:Word) (T x b L j:Nat) (A:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat)
    (pack:Packed A b L H D) (hn:n≤5) (hj:j≤n) (hx:x≤X.length+1) :
    iter (step .decision (some (code (spec n))) X) (cfg T 0 x (offset b L n) A) (j*(2*L+6))=
      cfg T (4*j) x (offset b L (n-j)) A := by
  induction j with
  | zero=>simp [iter]
  | succ j ih=>
    rw [Nat.succ_mul,iter_add,ih (by omega)]
    let i:=n-(j+1)
    have hi:i<5:=by dsimp [i];omega
    have hr:=PCMBackSector.rewindSector (spec n) (4*j) (back_at n j (by omega))
      X T x (offset b L i) L (H i) A (D i) (pack i hi) hx
    have hd:=dispatch n j (by omega) X T x (offset b L i) A hx (pack i hi).good
    rw [adjacent,show i+1=n-j by dsimp [i];omega] at hr
    rw [show 2*L+6=(2*L+5)+1 by omega,iter,hr,hd]

theorem backAll (n:Nat) (X:Word) (T x b L:Nat) (A:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat)
    (pack:Packed A b L H D) (hn:n≤5) (hx:x≤X.length+1) :
    iter (step .decision (some (code (spec n))) X) (cfg T 0 x (offset b L n) A) (n*(2*L+6)+1)=
      cfg T (spec n).q x b A := by
  have hr:=backPrefix n X T x b L n A H D pack hn (by omega) hx
  have hg:Good A:=(pack 0 (by decide)).good
  have ht:=step_live (spec n) X T (4*n) x b A (by simp [spec]) (read_good _ _ hg)
  rw [iter,hr]
  simpa [spec,offset,moveInput,moveHead,hx] using ht
#print axioms back_at
#print axioms dispatch
#print axioms backPrefix
#print axioms backAll
end ATG.PaperII.PCMTablesBackMany
