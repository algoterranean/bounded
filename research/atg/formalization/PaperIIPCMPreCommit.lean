import PaperIIPCMInitPacked

/-! The one-physical-tape full source driver is frozen immediately
before each source commit. Actual first commit extraction lets a
second physical tape count one source step, not all microsteps. -/
namespace ATG.PaperII.PCMPreCommit
set_option maxHeartbeats 1000000
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMFiveSector (Packed offset scanValue)
open PCMFiveWrites (heads vals editAll packed_after)
open PCMClockSplice (Good read_good set_good)
open PCMCutoff (iter iter_add)
open PCMSourceSimulator (Source rowId rowBase readBase readWidth limit dest sourceRow writes)
abbrev plain := PCMSourceSimulator.spec

def isCommit (P : Source) (s : Nat) : Bool :=
  decide (limit P≤s ∧ (s-limit P)%PCMSourceSimulator.rowWidth=130)

def action (P : Source) (s a z : Nat) : Action :=
  if isCommit P s then ⟨s,1,z,1⟩ else PCMSourceSimulator.action P s a z

def spec (P : Source) : PCMDecisionCounter.Spec where
  q:=(plain P).q
  action:=action P
  pos:=(plain P).pos
  legal:=by
    intro s a z hs ha hz
    unfold action
    split
    · simp [hz];omega
    · exact (plain P).legal s a z hs ha hz

theorem not_read (P : Source) (s p : Nat) (hs:s<P.q) (hp:p<readWidth) :
    isCommit P (readBase s+p)=false := by
  have h:readBase s+p<limit P:=(PCMSourceSimulator.read_decode P s p hs hp).1
  simp [isCommit,show ¬limit P≤readBase s+p by omega]

theorem not_row (P : Source) (r p : Nat) (hr:r<972*P.q) (hp:p<130) :
    isCommit P (rowBase P r+p)=false := by
  obtain ⟨h1,h2,h3⟩:=PCMSourceSimulator.row_decode_base P r p hr (by omega)
  simp [isCommit,h3,show p≠130 by omega]

theorem at_commit (P : Source) (r : Nat) :
    isCommit P (rowBase P r+130)=true := by
  unfold isCommit rowBase PCMSourceSimulator.rowWidth
  simp
  omega

theorem read_pass (P : Source) (s : Nat) (hs:s<P.q) :
    PCMLinkPasses.ReadPass (spec P) (readBase s) := by
  have R:=PCMSourceSimulator.read_pass P s hs
  refine ⟨R.room,?_⟩
  intro p a z hp ha hz
  have h:=not_read P s p hs (by unfold PCMFiveSector.base readWidth PCMFiveSector.q at *;omega)
  have hr:=R.rules p a z hp ha hz
  change PCMSourceSimulator.action P (readBase s+p) a z=shifted _ _ at hr
  simp [spec,action,h,hr]

theorem write_pass (P : Source) (r : Nat) (hr:r<972*P.q) :
    PCMLinkPasses.WritePass (spec P) (rowBase P r+20) (writes P r) := by
  have R:=PCMSourceSimulator.write_pass P r hr
  refine ⟨R.room,?_⟩
  intro p a z hp ha hz
  have h:=not_row P r (20+p) hr (by unfold PCMFiveWrites.q at hp;omega)
  have hs:rowBase P r+20+p=rowBase P r+(20+p):=by omega
  have h' : isCommit P (rowBase P r+20+p)=false:=by rw [hs];exact h
  have hr:=R.rules p a z hp ha hz
  change PCMSourceSimulator.action P (rowBase P r+20+p) a z=shifted _ _ at hr
  simp [spec,action,h',hr]

theorem back_pass1 (P : Source) (r : Nat) (hr:r<972*P.q) :
    PCMLinkPasses.BackPass (spec P) (rowBase P r) := by
  have R:=PCMSourceSimulator.back_pass1 P r hr
  refine ⟨R.room,?_⟩
  intro p a z hp ha hz
  have h:=not_row P r p hr (by omega)
  have hr:=R.rules p a z hp ha hz
  change PCMSourceSimulator.action P (rowBase P r+p) a z=shifted _ _ at hr
  simp [spec,action,h,hr]

theorem back_pass2 (P : Source) (r : Nat) (hr:r<972*P.q) :
    PCMLinkPasses.BackPass (spec P) (rowBase P r+110) := by
  have R:=PCMSourceSimulator.back_pass2 P r hr
  refine ⟨R.room,?_⟩
  intro p a z hp ha hz
  have h:=not_row P r (110+p) hr (by omega)
  have hs:rowBase P r+110+p=rowBase P r+(110+p):=by omega
  have h' : isCommit P (rowBase P r+110+p)=false:=by rw [hs];exact h
  have hr:=R.rules p a z hp ha hz
  change PCMSourceSimulator.action P (rowBase P r+110+p) a z=shifted _ _ at hr
  simp [spec,action,h',hr]

theorem live_match (P : Source) (F : ATG.PaperII.Word) (T s x k : Nat) (A : List Nat)
    (hs:s<(plain P).q) (hn:isCommit P s=false) (hA:Good A) :
    step .decision (some (code (spec P))) F (cfg T s x k A)=
      step .decision (some (code (plain P))) F (cfg T s x k A) := by
  have hw:=read_good A k hA
  rw [step_live (spec P) _ _ _ _ _ _ (show s<(spec P).q from hs) hw,step_live (plain P) _ _ _ _ _ _ hs hw]
  simp [spec,action,hn,PCMSourceSimulator.spec]

theorem select (P : Source) (F : ATG.PaperII.Word) (T s c x k : Nat) (A : List Nat)
    (hs:s<P.q) (hc:c<243) (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code (spec P))) F
      (cfg T (readBase s+PCMFiveSector.base 5 c) x k A)=
      cfg T (rowBase P (rowId s (inputSymbol F x) c)) x k A := by
  have hp:PCMFiveSector.base 5 c<readWidth:=by unfold PCMFiveSector.base readWidth PCMFiveSector.q;omega
  have hq:readBase s+PCMFiveSector.base 5 c<(plain P).q:=by
    change readBase s+PCMFiveSector.base 5 c<PCMSourceSimulator.q P
    have h:readBase s+PCMFiveSector.base 5 c<limit P:=(PCMSourceSimulator.read_decode P s _ hs hp).1
    unfold PCMSourceSimulator.q rowBase PCMSourceSimulator.rowWidth;omega
  rw [live_match _ _ _ _ _ _ _ hq (not_read _ _ _ hs hp) hA]
  exact PCMSourceSimulator.select _ _ _ _ _ _ _ _ hs hc hh hA

def run (P : Source) (F : ATG.PaperII.Word) (T s x b : Nat) (A : List Nat) (n : Nat) : Config :=
  iter (step .decision (some (code (spec P))) F) (cfg T s x b A) n

theorem prepare (P : Source) (F : ATG.PaperII.Word) (T s x b L : Nat)
    (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (hs:s<P.q) (hh:x≤F.length+1)
    (moves:∀ i<5,moveHead (H i) ((writes P (rowId s (inputSymbol F x) (scanValue H D 5))).dir i)≤L) :
    let r:=rowId s (inputSymbol F x) (scanValue H D 5)
    let W:=writes P r
    ∃ t,t≤40*L+151 ∧
      run P F T (readBase s) x b A t=cfg T (rowBase P r+130) x b (editAll W b L H A 5) ∧
      Packed (editAll W b L H A 5) b L (heads W H 5) (vals W H D 5) := by
  intro r W
  let f:=step .decision (some (code (spec P))) F
  let c:=cfg T (readBase s) x b A
  have hc:scanValue H D 5<243:=PCMFiveSector.scan_bound A b L H D pack 5 (by decide)
  have hr:r<972*P.q:=by
    dsimp [r,rowId]
    have ha:=inputSymbol_bound F x
    omega
  have hread:=PCMLinkPasses.readAll (spec P) (readBase s) (read_pass P s hs) F T x b L 5 A H D pack (by decide) hh
  have hselect:=select P F T s (scanValue H D 5) x (offset b L 5) A hs hc hh (pack 0 (by decide)).good
  have hback1:=PCMLinkPasses.backAll (spec P) (rowBase P r) (back_pass1 P r hr) F T x b L 5 A H D pack (by decide) hh
  obtain ⟨u,hu,hwr⟩:=PCMLinkPasses.writeAll (spec P) (rowBase P r+20) W (write_pass P r hr)
    F T x b L 5 A H D pack moves (by decide) hh
  have pp:=packed_after W A b L H D pack moves 5 (by decide)
  have hback2:=PCMLinkPasses.backAll (spec P) (rowBase P r+110) (back_pass2 P r hr) F T x b L 5
    (editAll W b L H A 5) (heads W H 5) (vals W H D 5) pp (by decide) hh
  let n:=5*(2*L+6)
  have h1:iter f c (n+1)=cfg T (rowBase P r) x (offset b L 5) A := by
    rw [iter]
    change f (iter (step .decision (some (code (spec P))) F) _ (5*(2*L+6)))=_
    rw [hread];exact hselect
  have h2:iter f c ((n+1)+n)=cfg T (rowBase P r+20) x b A := by
    rw [iter_add f c (n+1) n,h1]
    simpa [n,offset] using hback1
  have h3:iter f c (((n+1)+n)+u)=cfg T (rowBase P r+110) x (offset b L 5) (editAll W b L H A 5) := by
    rw [iter_add f c ((n+1)+n) u,h2]
    simpa [PCMFiveWrites.base] using hwr
  have h4:iter f c ((((n+1)+n)+u)+n)=cfg T (rowBase P r+130) x b (editAll W b L H A 5) := by
    rw [iter_add f c (((n+1)+n)+u) n,h3]
    simpa [n,offset,Nat.add_assoc] using hback2
  exact ⟨(((n+1)+n)+u)+n,by dsimp [n];omega,h4,pp⟩

theorem shape (P : Source) (F : ATG.PaperII.Word) (T s x b : Nat) (A : List Nat) (n : Nat)
    (hh:x≤F.length+1) (hA:Good A) :
    ∃ v y k B,run P F T s x b A n=cfg T v y k B ∧ y≤F.length+1 ∧ Good B := by
  induction n with
  | zero=>exact ⟨s,x,b,A,rfl,hh,hA⟩
  | succ n ih =>
    obtain ⟨v,y,k,B,he,hy,hB⟩:=ih
    by_cases hl:v<(spec P).q
    · let a:=(spec P).action v (inputSymbol F y) (B.getD k 0)
      obtain ⟨hd,hi,hw,hm⟩:=(spec P).legal v _ _ hl (inputSymbol_bound _ _) (read_good _ _ hB)
      refine ⟨a.dest,moveInput F.length y a.inputMove,moveHead k a.workMove,B.set k a.write,?_,
        moveInput_bound _ _ _,set_good _ _ _ hB hw⟩
      change step .decision (some (code (spec P))) F (run P F T s x b A n)=_
      rw [he,step_live _ _ _ _ _ _ _ hl (read_good _ _ hB)]
    · refine ⟨v,y,k,B,?_,hy,hB⟩
      change step .decision (some (code (spec P))) F (run P F T s x b A n)=_
      rw [he]
      exact terminal_frozen (show (code (spec P)).q≤(cfg T v y k B).state from by change (spec P).q≤v;omega)

theorem commit_frozen (P : Source) (F : ATG.PaperII.Word) (T s x b : Nat) (A : List Nat)
    (hc:isCommit P s=true) (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code (spec P))) F (cfg T s x b A)=cfg T s x b A := by
  by_cases hl:s<(spec P).q
  · rw [step_live _ _ _ _ _ _ _ hl (read_good _ _ hA)]
    simp [spec,action,hc,moveInput,moveHead,Nat.min_eq_right hh]
  · exact terminal_frozen (show (code (spec P)).q≤(cfg T s x b A).state by change (spec P).q≤s;omega)

theorem freeze_at_commit (P : Source) (F : ATG.PaperII.Word) (T s x b : Nat) (A : List Nat) (n m : Nat)
    (hh:x≤F.length+1) (hA:Good A) (hc:isCommit P (run P F T s x b A n).state=true) :
    run P F T s x b A (n+m)=run P F T s x b A n := by
  obtain ⟨v,y,k,B,he,hy,hB⟩:=shape P F T s x b A n hh hA
  have hv:isCommit P v=true:=by rw [he] at hc;exact hc
  unfold run
  rw [iter_add]
  change iter (step .decision (some (code (spec P))) F) (run P F T s x b A n) m=run P F T s x b A n
  rw [he]
  induction m with
  | zero=>rfl
  | succ m ih=>rw [iter,ih];exact commit_frozen _ _ _ _ _ _ _ hv hy hB

theorem freeze_at_terminal (P : Source) (F : ATG.PaperII.Word) (T s x b : Nat) (A : List Nat) (n m : Nat)
    (hc:(spec P).q≤(run P F T s x b A n).state) :
    run P F T s x b A (n+m)=run P F T s x b A n := by
  unfold run
  rw [iter_add]
  change iter (step .decision (some (code (spec P))) F) (run P F T s x b A n) m=run P F T s x b A n
  induction m with
  | zero=>rfl
  | succ m ih=>rw [iter,ih];exact terminal_frozen hc

theorem first_commit (P : Source) (F : ATG.PaperII.Word) (T s x b L : Nat)
    (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (hs:s<P.q) (hh:x≤F.length+1)
    (moves:∀ i<5,moveHead (H i) ((writes P (rowId s (inputSymbol F x) (scanValue H D 5))).dir i)≤L) :
    let r:=rowId s (inputSymbol F x) (scanValue H D 5)
    let W:=writes P r
    ∃ t,t≤40*L+151 ∧
      run P F T (readBase s) x b A t=cfg T (rowBase P r+130) x b (editAll W b L H A 5) ∧
      (∀ j<t, isCommit P (run P F T (readBase s) x b A j).state=false ∧
        (run P F T (readBase s) x b A j).state<(spec P).q) ∧
      Packed (editAll W b L H A 5) b L (heads W H 5) (vals W H D 5) := by
  intro r W
  obtain ⟨t,ht,he,hp⟩:=prepare P F T s x b L A H D pack hs hh moves
  have hc : isCommit P (run P F T (readBase s) x b A t).state=true := by
    rw [he];exact at_commit P r
  let E:=fun j=>isCommit P (run P F T (readBase s) x b A j).state=true
  have hE:∃ j,E j:=⟨t,hc⟩
  let j:=Nat.find hE
  have hj:j≤t:=Nat.find_min' hE hc
  have hjE:E j:=Nat.find_spec hE
  have hsame : run P F T (readBase s) x b A t=run P F T (readBase s) x b A j := by
    rw [show t=j+(t-j) by omega,freeze_at_commit _ _ _ _ _ _ _ _ _ hh (pack 0 (by decide)).good hjE]
  refine ⟨j,by omega,hsame.symm.trans he,?_,hp⟩
  intro k hk
  have hn:=Nat.find_min hE hk
  have hn' : isCommit P (run P F T (readBase s) x b A k).state=false := Bool.eq_false_iff.mpr hn
  refine ⟨hn',?_⟩
  by_contra hterm
  have hterm':(spec P).q≤(run P F T (readBase s) x b A k).state:=by omega
  have hsame2 : run P F T (readBase s) x b A j=run P F T (readBase s) x b A k := by
    rw [show j=k+(j-k) by omega,freeze_at_terminal _ _ _ _ _ _ _ _ _ hterm']
  change isCommit P (run P F T (readBase s) x b A j).state=true at hjE
  rw [hsame2,hn'] at hjE
  contradiction

#print axioms prepare
#print axioms first_commit
end ATG.PaperII.PCMPreCommit
