import PaperIIProducerTraceLayout
/-! Actual packed source-sector wire emitter for a fixed chronological row.
Three modes emit respectively the one-hot virtual head flags, two-bit
work-cell trits, and padded search-output bits. A native finite state
controller follows real alternating physical flag/data cells and stops only
at the actual trit-2 boundary flag. Both physical tapes are preserved. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TraceSectorEmit
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
inductive Mode where | heads | cells | output
  deriving DecidableEq

def stride : Mode→Nat | .cells=>3 | _=>2
def pairBits (m:Mode) (f v:Nat):Word:=
  match m with
  | .heads=>[f==1]
  | .cells=>beBits 2 v
  | .output=>[v==2]
def action (m:Mode) (s _a w v:Nat):Action:=
  if s=0 then ⟨1,1,w,2,v,1,0⟩ else
  if s=1 then ⟨2,1,w,2,v,1,0⟩ else
  if s=2 then
    if w=2 then ⟨5,1,w,1,v,1,0⟩
    else ⟨3,1,w,2,v,1,if m=.heads then (if w=1 then 2 else 1) else 0⟩
  else if s=3 then
    match m with
    | .heads=>⟨2,1,w,2,v,1,0⟩
    | .cells=>⟨4,1,w,1,v,1,if w=2 then 2 else 1⟩
    | .output=>⟨2,1,w,2,v,1,if w=2 then 2 else 1⟩
  else ⟨2,1,w,2,v,1,if w=1 then 2 else 1⟩

def spec (m:Mode):Spec where
  q:=5
  action:=action m
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    have hc:s=0∨s=1∨s=2∨s=3∨s=4:=by omega
    have hwc:w=0∨w=1∨w=2:=by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl <;>
      rcases hwc with rfl|rfl|rfl <;> cases m <;> simp [action,hv]

theorem tick (m:Mode) (X:Word) (T s h k l:Nat) (A B:List Nat) (out:Word)
    (hs:s<5) (hh:h≤X.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code (spec m))) X (cfg T s h k l A B out)=
      let r:=action m s (inputSymbol X h) (A.getD k 0) (B.getD l 0)
      cfg T r.dest h (moveHead k r.workMove) l A B (out++appendAction .search r.out) := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  let r:=action m s (inputSymbol X h) (A.getD k 0) (B.getD l 0)
  have hr:r.inputMove=1∧r.write=A.getD k 0∧r.write2=B.getD l 0∧r.workMove2=1:=by
    cases m <;> dsimp [r,action] <;> split <;> (try split) <;> (try split) <;> (try split) <;> simp
  obtain ⟨hi,hw,hv,hm⟩:=hr
  change cfg T r.dest (moveInput X.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
    (A.set k r.write) (B.set l r.write2) (out++appendAction .search r.out)=_
  rw [hi,hw,hv,hm,PCMRight.set_same,PCMRight.set_same]
  simp [moveInput,moveHead,hh,r]

theorem start (m:Mode) (X:Word) (T h b l:Nat) (A B:List Nat) (out:Word)
    (hh:h≤X.length+1) (gA:Good A) (gB:Good B) :
    iter (step .search (some (code (spec m))) X) (cfg T 0 h b l A B out) 2=
      cfg T 2 h (flag b 0) l A B out := by
  have h0:=tick m X T 0 h b l A B out (by decide) hh gA gB
  have h1:=tick m X T 1 h (b+1) l A B out (by decide) hh gA gB
  simp [action,moveHead,appendAction] at h0 h1
  simp only [iter]
  rw [h0,h1];rfl

theorem emitPair (m:Mode) (X:Word) (T h b l j f v:Nat) (A B:List Nat) (out:Word)
    (hh:h≤X.length+1) (gA:Good A) (gB:Good B)
    (hf:f<2) (hv:v<3) (hf':A.getD (flag b j) 0=f) (hv':A.getD (cell b j) 0=v) :
    iter (step .search (some (code (spec m))) X) (cfg T 2 h (flag b j) l A B out) (stride m)=
      cfg T 2 h (flag b (j+1)) l A B (out++pairBits m f v) := by
  have h0:=tick m X T 2 h (flag b j) l A B out (by decide) hh gA gB
  rw [hf'] at h0
  have hp:flag b j+1=cell b j:=rfl
  have hp':cell b j+1=flag b (j+1):=by unfold flag cell;omega
  have hc:f=0∨f=1:=by omega
  have hvc:v=0∨v=1∨v=2:=by omega
  cases m with
  | heads=>
    have h1:=tick .heads X T 3 h (cell b j) l A B (out++[f==1]) (by decide) hh gA gB
    rcases hc with rfl|rfl <;> simp [action,moveHead,appendAction] at h0 h1
    all_goals simp only [stride,iter,pairBits]; rw [h0,hp,h1,hp'];rfl
  | cells=>
    have h1:=tick .cells X T 3 h (cell b j) l A B out (by decide) hh gA gB
    have h2:=tick .cells X T 4 h (cell b j) l A B (out++[v==2]) (by decide) hh gA gB
    rw [hv'] at h1 h2
    rcases hc with rfl|rfl <;> rcases hvc with rfl|rfl|rfl <;>
      simp [action,moveHead,appendAction] at h0 h1 h2
    all_goals simp only [stride,iter,pairBits];rw [h0,hp,h1,h2,hp'];rfl
  | output=>
    have h1:=tick .output X T 3 h (cell b j) l A B out (by decide) hh gA gB
    rw [hv'] at h1
    rcases hc with rfl|rfl <;> rcases hvc with rfl|rfl|rfl <;> simp [action,moveHead,appendAction] at h0 h1
    all_goals simp only [stride,iter,pairBits];rw [h0,hp,h1,hp'];rfl

def bitsAt (m:Mode) (h:Nat) (D:Nat→Nat) (j:Nat):Word:=
  pairBits m (if j=h then 1 else 0) (D j)
def sectorBits (m:Mode) (h:Nat) (D:Nat→Nat) (n:Nat):Word:=
  (List.range n).flatMap (bitsAt m h D)
theorem prefix_run (m:Mode) (X:Word) (T h b L l n v:Nat) (A B:List Nat) (D:Nat→Nat) (out:Word)
    (hh:h≤X.length+1) (gB:Good B) (S:Sector A b L v D) (hn:n≤L+1) :
    iter (step .search (some (code (spec m))) X) (cfg T 2 h (flag b 0) l A B out) (n*stride m)=
      cfg T 2 h (flag b n) l A B (out++sectorBits m v D n) := by
  induction n with
  | zero=>simp [iter,sectorBits]
  | succ n ih=>
    rw [Nat.succ_mul,iter_add,ih (by omega)]
    have hf:(if n=v then 1 else 0)<2:=by split <;> decide
    have hd:D n<3:=by rw [←S.cells n (by omega)];exact read_good _ _ S.good
    rw [emitPair m X T h b l n _ _ A B _ hh S.good gB hf hd (S.flags n (by omega)) (S.cells n (by omega))]
    simp [sectorBits,List.range_succ,bitsAt,List.append_assoc]

theorem sector_run (m:Mode) (X:Word) (T h b L l v:Nat) (A B:List Nat) (D:Nat→Nat) (out:Word)
    (hh:h≤X.length+1) (gB:Good B) (S:Sector A b L v D) :
    iter (step .search (some (code (spec m))) X) (cfg T 0 h b l A B out) (3+(L+1)*stride m)=
      cfg T (spec m).q h (stop b L) l A B (out++sectorBits m v D (L+1)) := by
  have h0:=start m X T h b l A B out hh S.good gB
  have h1:=prefix_run m X T h b L l (L+1) v A B D out hh gB S (by omega)
  have h2:=tick m X T 2 h (stop b L) l A B (out++sectorBits m v D (L+1)) (by decide) hh S.good gB
  rw [S.right] at h2
  simp [action,moveHead,appendAction,spec] at h2
  rw [show 3+(L+1)*stride m=(2+(L+1)*stride m)+1 by omega,iter,iter_add,h0,h1]
  exact h2

#print axioms tick
#print axioms start
#print axioms emitPair
#print axioms prefix_run
#print axioms sector_run
end ATG.PaperII.TraceSectorEmit
