import PaperIIPCMLinkPasses

/-! Actual finite controller for an arbitrary fixed five-work-tape
decision source. All five virtual tapes reside in one physical work
tape. Each simulated source transition reads the five actual marked
cells, combines them with the actual current input symbol to select
its fixed native transition, rewinds the physical work tape, writes
and moves all five virtual heads, rewinds again, then commits actual
input movement and source state. No oracle for source action. -/
namespace ATG.PaperII.PCMSourceSimulator
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMFiveSector (Packed offset scanValue)
open PCMFiveWrites (RowActions heads vals editAll packed_after)
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
abbrev Source := PCMDecisionFull.Spec

def readWidth := PCMFiveSector.q
def readBase (s : Nat) := readWidth*s
def limit (P : Source) := readBase P.q
def rowWidth := 131
def rowId (s a c : Nat) := 972*s+243*a+c
def rowBase (P : Source) (r : Nat) := limit P+rowWidth*r
def q (P : Source) := rowBase P (972*P.q)

def dest (P : Source) (s : Nat) := if s<P.q then readBase s else if s=P.q then q P else q P+1

def sourceRow (P : Source) (r : Nat) : PCMDecisionFull.Action :=
  P.action (r/972) (r%972/243) (r%243/81) (r%81/27) (r%27/9) (r%9/3) (r%3)

theorem sourceRow_legal (P : Source) (r : Nat) (hr:r<972*P.q) :
    let a:=sourceRow P r
    a.dest≤P.q+1 ∧ a.inputMove<3 ∧ a.write1<3 ∧ a.move1<3 ∧ a.write2<3 ∧ a.move2<3 ∧
      a.write3<3 ∧ a.move3<3 ∧ a.write4<3 ∧ a.move4<3 ∧ a.write5<3 ∧ a.move5<3 :=
  P.legal _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

def writes (P : Source) (r : Nat) : RowActions where
  w i := if r<972*P.q then
    let a:=sourceRow P r
    if i=0 then a.write1 else if i=1 then a.write2 else if i=2 then a.write3 else if i=3 then a.write4 else a.write5
    else 0
  dir i := if r<972*P.q then
    let a:=sourceRow P r
    if i=0 then a.move1 else if i=1 then a.move2 else if i=2 then a.move3 else if i=3 then a.move4 else a.move5
    else 1
  legal := by
    intro i hi
    by_cases hr:r<972*P.q
    · obtain ⟨_,_,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=sourceRow_legal P r hr
      have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp [hr,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
    · simp [hr]

def action (P : Source) (s a z : Nat) : Action :=
  if s<limit P then
    let k:=s/readWidth
    let p:=s%readWidth
    if p<PCMFiveSector.base 5 0 then
      shifted (readBase k) (PCMFiveSector.action p a z)
    else
      ⟨rowBase P (rowId k a ((p/14)%243)),1,z,1⟩
  else
    let r:=(s-limit P)/rowWidth
    let p:=(s-limit P)%rowWidth
    if p<20 then shifted (rowBase P r) (PCMLinkPasses.backAction p z)
    else if p<110 then shifted (rowBase P r+20) (PCMFiveWrites.action (writes P r) (p-20) a z)
    else if p<130 then shifted (rowBase P r+110) (PCMLinkPasses.backAction (p-110) z)
    else ⟨dest P (sourceRow P r).dest,(sourceRow P r).inputMove,z,1⟩

theorem back_legal (p z : Nat) (hp:p<20) (hz:z<3) :
    (PCMLinkPasses.backAction p z).dest≤20 ∧
    (PCMLinkPasses.backAction p z).inputMove<3 ∧
    (PCMLinkPasses.backAction p z).write<3 ∧
    (PCMLinkPasses.backAction p z).workMove<3 := by
  have hk:p/4<5:=by omega
  have hc:p%4=0 ∨ p%4=1 ∨ p%4=2 ∨ p%4=3:=by omega
  rcases hc with h|h|h|h <;> simp [PCMLinkPasses.backAction,h,PCMBackSector.backward,shifted,hz] <;>
    try omega
  all_goals by_cases he:z=2 <;> simp [he,hz] <;> omega

theorem dest_bound (P : Source) (s : Nat) : dest P s≤q P+1 := by
  unfold dest
  split
  · rename_i h
    unfold q rowBase limit readBase readWidth PCMFiveSector.q
    omega
  · split <;> omega

def spec (P : Source) : PCMDecisionCounter.Spec where
  q := q P
  action := action P
  pos := by unfold q rowBase limit readBase readWidth rowWidth PCMFiveSector.q; have:=P.pos;omega
  legal := by
    intro s a z hs ha hz
    unfold action
    split
    · rename_i hs'
      dsimp
      have hk:s/readWidth<P.q:=by unfold limit readBase readWidth PCMFiveSector.q at *;omega
      split
      · rename_i hp
        have hpl:s%readWidth<PCMFiveSector.spec.q:=by
          change s%readWidth<readWidth; unfold readWidth PCMFiveSector.q;omega
        obtain ⟨h1,h2,h3,h4⟩:=PCMFiveSector.spec.legal _ a z hpl ha hz
        change (PCMFiveSector.action (s%readWidth) a z).dest≤readWidth+1 at h1
        change (PCMFiveSector.action (s%readWidth) a z).inputMove<3 at h2
        change (PCMFiveSector.action (s%readWidth) a z).write<3 at h3
        change (PCMFiveSector.action (s%readWidth) a z).workMove<3 at h4
        simp [shifted,h2,h3,h4]
        unfold q rowBase limit readBase readWidth rowWidth PCMFiveSector.q at *
        have:=P.pos;omega
      · simp [hz]
        unfold q rowBase rowId readWidth rowWidth PCMFiveSector.q at *
        omega
    · dsimp
      have hr:(s-limit P)/rowWidth<972*P.q:=by unfold q rowBase rowWidth at hs;unfold rowWidth;omega
      split
      · rename_i hp
        obtain ⟨h1,h2,h3,h4⟩:=back_legal _ z hp hz
        simp [shifted,h2,h3,h4]
        unfold q rowBase rowWidth at *
        omega
      · split
        · rename_i hp
          have hpl:(s-limit P)%rowWidth-20<(PCMFiveWrites.spec (writes P ((s-limit P)/rowWidth))).q:=by
            change (s-limit P)%rowWidth-20<90;omega
          obtain ⟨h1,h2,h3,h4⟩:=(PCMFiveWrites.spec (writes P ((s-limit P)/rowWidth))).legal _ a z hpl ha hz
          change (PCMFiveWrites.action (writes P ((s-limit P)/rowWidth)) ((s-limit P)%rowWidth-20) a z).dest≤91 at h1
          simp [PCMFiveWrites.spec] at h2 h3 h4
          simp [shifted,h2,h3,h4]
          unfold q rowBase rowWidth at *
          omega
        · split
          · rename_i hp
            obtain ⟨h1,h2,h3,h4⟩:=back_legal ((s-limit P)%rowWidth-110) z (by omega) hz
            simp [shifted,h2,h3,h4]
            unfold q rowBase rowWidth at *
            omega
          · exact ⟨dest_bound P _,(sourceRow_legal P _ hr).2.1,hz,by simp⟩

theorem row_decode (s a c : Nat) (ha:a<4) (hc:c<243) :
    rowId s a c/972=s ∧ rowId s a c%972/243=a ∧
      rowId s a c%243=c := by unfold rowId; omega

theorem read_decode (P : Source) (s p : Nat) (hs:s<P.q) (hp:p<readWidth) :
    readBase s+p<limit P ∧ (readBase s+p)/readWidth=s ∧ (readBase s+p)%readWidth=p := by
  change readBase s+p<readBase P.q ∧ _
  unfold readBase readWidth PCMFiveSector.q at *
  omega

theorem row_decode_base (P : Source) (r p : Nat) (_hr:r<972*P.q) (hp:p<131) :
    ¬rowBase P r+p<limit P ∧ (rowBase P r+p-limit P)/rowWidth=r ∧ (rowBase P r+p-limit P)%rowWidth=p := by
  unfold rowBase rowWidth
  omega

theorem read_pass (P : Source) (s : Nat) (hs:s<P.q) :
    PCMLinkPasses.ReadPass (spec P) (readBase s) := by
  refine ⟨by change readBase s+readWidth≤q P; unfold q rowBase limit readBase readWidth PCMFiveSector.q rowWidth;omega,?_⟩
  intro p a z hp ha hz
  obtain ⟨h1,h2,h3⟩:=read_decode P s p hs (by unfold PCMFiveSector.base readWidth PCMFiveSector.q at *;omega)
  simp [spec,action,h1,h2,h3,hp]

theorem back_pass1 (P : Source) (r : Nat) (hr:r<972*P.q) :
    PCMLinkPasses.BackPass (spec P) (rowBase P r) := by
  refine ⟨by change rowBase P r+20<q P; unfold q rowBase rowWidth;omega,?_⟩
  intro p a z hp ha hz
  obtain ⟨h1,h2,h3⟩:=row_decode_base P r p hr (by omega)
  simp [spec,action,h1,h2,h3,hp]

theorem write_pass (P : Source) (r : Nat) (hr:r<972*P.q) :
    PCMLinkPasses.WritePass (spec P) (rowBase P r+20) (writes P r) := by
  refine ⟨by change rowBase P r+20+90<q P; unfold q rowBase rowWidth;omega,?_⟩
  intro p a z hp ha hz
  obtain ⟨h1,h2,h3⟩:=row_decode_base P r (20+p) hr (by unfold PCMFiveWrites.q at hp;omega)
  rw [show rowBase P r+20+p=rowBase P r+(20+p) by omega]
  have hp':20+p<110:=by unfold PCMFiveWrites.q at hp;omega
  simp [spec,action,h1,h2,h3,hp',show ¬20+p<20 by omega]

theorem back_pass2 (P : Source) (r : Nat) (hr:r<972*P.q) :
    PCMLinkPasses.BackPass (spec P) (rowBase P r+110) := by
  refine ⟨by change rowBase P r+110+20<q P; unfold q rowBase rowWidth;omega,?_⟩
  intro p a z hp ha hz
  obtain ⟨h1,h2,h3⟩:=row_decode_base P r (110+p) hr (by omega)
  rw [show rowBase P r+110+p=rowBase P r+(110+p) by omega]
  simp [spec,action,h1,h2,h3,show ¬110+p<20 by omega,show ¬110+p<110 by omega,show 110+p<130 by omega]

theorem select (P : Source) (F : ATG.PaperII.Word) (T s c x k : Nat) (A : List Nat)
    (hs:s<P.q) (hc:c<243) (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code (spec P))) F
      (cfg T (readBase s+PCMFiveSector.base 5 c) x k A)=
      cfg T (rowBase P (rowId s (inputSymbol F x) c)) x k A := by
  have hp:PCMFiveSector.base 5 c<readWidth:=by unfold PCMFiveSector.base readWidth PCMFiveSector.q;omega
  obtain ⟨h1,h2,h3⟩:=read_decode P s _ hs hp
  have hq:readBase s+PCMFiveSector.base 5 c<(spec P).q:=by
    change readBase s+PCMFiveSector.base 5 c<q P
    unfold q rowBase rowWidth;omega
  rw [step_live _ _ _ _ _ _ _ hq (read_good _ _ hA)]
  have h4:¬PCMFiveSector.base 5 c<PCMFiveSector.base 5 0:=by unfold PCMFiveSector.base;omega
  have h5:(PCMFiveSector.base 5 c/14)%243=c:=by unfold PCMFiveSector.base;omega
  simp [spec,action,h1,h2,h3,h4,h5,moveInput,moveHead,Nat.min_eq_right hh]

theorem commit (P : Source) (F : ATG.PaperII.Word) (T r x k : Nat) (A : List Nat)
    (hr:r<972*P.q) (hA:Good A) :
    step .decision (some (code (spec P))) F
      (cfg T (rowBase P r+130) x k A)=
      cfg T (dest P (sourceRow P r).dest) (moveInput F.length x (sourceRow P r).inputMove) k A := by
  have hs:rowBase P r+130<(spec P).q:=by change rowBase P r+130<q P;unfold q rowBase rowWidth;omega
  rw [step_live _ _ _ _ _ _ _ hs (read_good _ _ hA)]
  obtain ⟨h1,h2,h3⟩:=row_decode_base P r 130 hr (by omega)
  simp [spec,action,h1,h2,h3,moveHead]

theorem scan_digits (H : Nat→Nat) (D : Nat→Nat→Nat) (h:∀ i<5,D i (H i)<3) :
    let c:=scanValue H D 5
    c/81=D 0 (H 0) ∧ c%81/27=D 1 (H 1) ∧
      c%27/9=D 2 (H 2) ∧ c%9/3=D 3 (H 3) ∧ c%3=D 4 (H 4) := by
  intro c
  have h0:=h 0 (by decide)
  have h1:=h 1 (by decide)
  have h2:=h 2 (by decide)
  have h3:=h 3 (by decide)
  have h4:=h 4 (by decide)
  dsimp [c,scanValue]
  omega

theorem source_row_exact (P : Source) (F : ATG.PaperII.Word) (s x : Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (hc:scanValue H D 5<243) (hw:∀ i<5,D i (H i)<3) :
    sourceRow P (rowId s (inputSymbol F x) (scanValue H D 5))=
      P.action s (inputSymbol F x) (D 0 (H 0)) (D 1 (H 1)) (D 2 (H 2)) (D 3 (H 3)) (D 4 (H 4)) := by
  obtain ⟨h1,h2,h3⟩:=row_decode s (inputSymbol F x) (scanValue H D 5) (inputSymbol_bound _ _) hc
  obtain ⟨h4,h5,h6,h7,h8⟩:=scan_digits H D hw
  unfold sourceRow
  rw [h1,h2,h3,h4]
  congr 1
  · unfold rowId
    have he:(972*s+243*inputSymbol F x+scanValue H D 5)%81=scanValue H D 5%81:=by omega
    rw [he,h5]
  · unfold rowId
    have he:(972*s+243*inputSymbol F x+scanValue H D 5)%27=scanValue H D 5%27:=by omega
    rw [he,h6]
  · unfold rowId
    have he:(972*s+243*inputSymbol F x+scanValue H D 5)%9=scanValue H D 5%9:=by omega
    rw [he,h7]
  · unfold rowId
    have he:(972*s+243*inputSymbol F x+scanValue H D 5)%3=scanValue H D 5%3:=by omega
    rw [he,h8]

/-- Full source transition with genuine physical scans, fixed table row
selection, all five writes and independent virtual head movements,
real rewind and actual read-only input movement. Physical one-work
native code; capacity L may be any sufficiently large source horizon. -/
theorem simulated_step (P : Source) (F : ATG.PaperII.Word) (T s x b L : Nat)
    (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (hs:s<P.q) (hh:x≤F.length+1)
    (moves:∀ i<5,moveHead (H i) ((writes P (rowId s (inputSymbol F x) (scanValue H D 5))).dir i)≤L) :
    let r:=rowId s (inputSymbol F x) (scanValue H D 5)
    let W:=writes P r
    ∃ t,t≤40*L+152 ∧
      iter (step .decision (some (code (spec P))) F) (cfg T (readBase s) x b A) t=
        cfg T (dest P (sourceRow P r).dest) (moveInput F.length x (sourceRow P r).inputMove) b
          (editAll W b L H A 5) ∧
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
  have hcommit:=commit P F T r x b (editAll W b L H A 5) (hr) (pp 0 (by decide)).good
  let n:=5*(2*L+6)
  have h1:iter f c (n+1)=cfg T (rowBase P r) x (offset b L 5) A := by
    rw [iter]
    change f (iter (step .decision (some (code (spec P))) F) _ (5*(2*L+6)))=_
    rw [hread,show readBase s+PCMFiveSector.base 5 (scanValue H D 5)=readBase s+PCMFiveSector.base 5 (scanValue H D 5) from rfl]
    exact hselect
  have h2:iter f c ((n+1)+n)=cfg T (rowBase P r+20) x b A := by
    rw [iter_add f c (n+1) n,h1]
    simpa [n,offset] using hback1
  have h3:iter f c (((n+1)+n)+u)=cfg T (rowBase P r+110) x (offset b L 5) (editAll W b L H A 5) := by
    rw [iter_add f c ((n+1)+n) u,h2]
    simpa [PCMFiveWrites.base] using hwr
  have h4:iter f c ((((n+1)+n)+u)+n)=cfg T (rowBase P r+130) x b (editAll W b L H A 5) := by
    rw [iter_add f c (((n+1)+n)+u) n,h3]
    simpa [n,offset,Nat.add_assoc] using hback2
  refine ⟨(((n+1)+n)+u)+n+1,by dsimp [n];omega,?_,pp⟩
  change iter f c _=_
  rw [iter,h4];exact hcommit

#print axioms read_pass
#print axioms write_pass
#print axioms back_pass1
#print axioms back_pass2
#print axioms source_row_exact
#print axioms simulated_step
end ATG.PaperII.PCMSourceSimulator
