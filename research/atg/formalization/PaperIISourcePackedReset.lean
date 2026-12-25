import PaperIISourcePackedTotal
/-! Actual one-selected-work-tape reset microcontroller. It locates
physical origin by the actual header 2, scans to actual unallocated
header 0, and reverses clearing each real allocated header and datum.
The other physical work tape and input/output are untouched. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourcePackedReset
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.SourceSearchTwin
open ATG.PaperII.SourcePackedCells ATG.PaperII.SourcePackedCleanupCells
open ATG.PaperII.SourcePackedWhole
abbrev Bits := PaperI.Native.Bits

structure Act where
  dest : Nat
  write : Nat
  move : Nat

def one (s w : Nat) : Act :=
  if s=0 then if w=2 then ⟨2,w,1⟩ else ⟨1,w,0⟩
  else if s=1 then ⟨0,w,0⟩
  else if s=2 then if w=0 then ⟨4,w,0⟩ else ⟨3,w,2⟩
  else if s=3 then ⟨2,w,2⟩
  else if s=4 then ⟨5,0,0⟩
  else if w=2 then ⟨6,2,1⟩ else ⟨4,0,0⟩

theorem one_legal (s w : Nat) (hs:s<6) (hw:w<3) :
    (one s w).dest≤7 ∧ (one s w).write<3 ∧ (one s w).move<3 := by
  have he:s=0∨s=1∨s=2∨s=3∨s=4∨s=5:=by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [one,hw] <;> split <;> simp [hw]

def action (b : Bool) (s _ w v : Nat) : Action :=
  let a:=one s (if b then v else w)
  if b then ⟨a.dest,1,w,1,a.write,a.move,0⟩
  else ⟨a.dest,1,a.write,a.move,v,1,0⟩

def resetSpec (b:Bool) : Spec where
  q:=6
  action:=action b
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    cases b
    · obtain ⟨hd,hr,hm⟩:=one_legal s w hs hw
      exact ⟨hd,by change 1<3;decide,hr,hm,hv,by change 1<3;decide,by change 0<3;decide⟩
    · obtain ⟨hd,hr,hm⟩:=one_legal s v hs hv
      exact ⟨hd,by change 1<3;decide,hw,by change 1<3;decide,hr,hm,by change 0<3;decide⟩

def cfgR (b:Bool) (s i h k : Nat) (A B : List Nat) (o:Bits) : Config :=
  if b then cfg s i k h B A o else cfg s i h k A B o

def tick (b:Bool) (x:Bits) (c:Config) := step .search (some (code (resetSpec b))) x c

theorem stepR (b:Bool) (x:Bits) (s i h k : Nat) (A B : List Nat) (o:Bits)
    (hs:s<6) (hi:i≤x.length+1) (ha:A.getD h 0<3) (hb:B.getD k 0<3)
    (hB:k<B.length) :
    tick b x (cfgR b s i h k A B o)=
      let r:=one s (A.getD h 0)
      cfgR b r.dest i (moveHead h r.move) k (A.set h r.write) B o := by
  have he:B.set k (B.getD k 0)=B:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hB]
    simp
  simp only [List.getD_eq_getElem?_getD] at he
  cases b
  · unfold tick cfgR
    simp only [Bool.false_eq_true,if_false]
    rw [step_live (resetSpec false) x s i h k A B o hs ha hb]
    simp [resetSpec,action,moveInput,moveHead,Nat.min_eq_right hi,appendAction,he]
  · unfold tick cfgR
    simp only [if_true]
    rw [step_live (resetSpec true) x s i k h B A o hs hb ha]
    simp [resetSpec,action,moveInput,moveHead,Nat.min_eq_right hi,appendAction,he]

theorem rewind_one (b:Bool) (x:Bits) (T m i h k:Nat) (f:Nat→Nat) (B:List Nat) (o:Bits)
    (hi:i≤x.length+1) (hh:2*h≤T) (hp:0<h) (hf:∀ j,f j<3)
    (hb:B.getD k 0<3) (hB:k<B.length) :
    iterate (tick b x) (cfgR b 0 i (2*h) k (packed T m f) B o) 2=
      cfgR b 0 i (2*(h-1)) k (packed T m f) B o := by
  rw [show (2:Nat)=1+1 by decide,iterate,show (1:Nat)=0+1 by decide,iterate]
  change tick b x (tick b x (cfgR b 0 i (2*h) k (packed T m f) B o))=_
  rw [stepR b x 0 i (2*h) k _ B o (by decide) hi (packed_good _ _ _ hf _) hb hB,
    packed_header T m h f hh]
  have hn:SourcePackedCells.header m h≠2:=by
    simp [SourcePackedCells.header,show h≠0 by omega]; split<;>decide
  simp only [one,if_true,if_neg hn]
  rw [←packed_header T m h f hh,preserve T m (2*h) f hh]
  rw [stepR b x 1 i (moveHead (2*h) 0) k _ B o (by decide) hi (packed_good _ _ _ hf _) hb hB]
  have hr:moveHead (2*h) 0≤T:=by unfold moveHead;omega
  simp only [one,show ¬(1:Nat)=0 by decide,if_false,if_true]
  rw [preserve T m _ f hr]
  have he:moveHead (moveHead (2*h) 0) 0=2*(h-1):=by unfold moveHead;omega
  rw [he]

theorem rewind_all (b:Bool) (x:Bits) (T m i h k:Nat) (f:Nat→Nat) (B:List Nat) (o:Bits)
    (hi:i≤x.length+1) (hh:2*h≤T) (hf:∀ j,f j<3)
    (hb:B.getD k 0<3) (hB:k<B.length) :
    iterate (tick b x) (cfgR b 0 i (2*h) k (packed T m f) B o) (2*h)=
      cfgR b 0 i 0 k (packed T m f) B o := by
  induction h with
  | zero=>rfl
  | succ h ih=>
    calc
      _ = iterate (tick b x) (cfgR b 0 i (2*(h+1)) k (packed T m f) B o) (2+2*h) := by congr 1 <;> omega
      _ = _ := by
        rw [iter_add,rewind_one b x T m i (h+1) k f B o hi hh (by omega) hf hb hB]
        simp only [Nat.add_sub_cancel]
        exact ih (by omega)

theorem turn_origin (b:Bool) (x:Bits) (T m i k:Nat) (f:Nat→Nat) (B:List Nat) (o:Bits)
    (hi:i≤x.length+1) (hf:∀ j,f j<3) (hb:B.getD k 0<3) (hB:k<B.length) :
    tick b x (cfgR b 0 i 0 k (packed T m f) B o)=cfgR b 2 i 0 k (packed T m f) B o := by
  rw [stepR b x 0 i 0 k _ B o (by decide) hi (packed_good _ _ _ hf _) hb hB]
  have he:(packed T m f).getD 0 0=2:=by simpa [SourcePackedCells.header] using packed_header T m 0 f (by omega)
  rw [he]
  change cfgR b 2 i 0 k ((packed T m f).set 0 2) B o=_
  rw [←he,preserve T m 0 f (by omega)]

theorem scan_one (b:Bool) (x:Bits) (T m i j k:Nat) (f:Nat→Nat) (B:List Nat) (o:Bits)
    (hi:i≤x.length+1) (hh:2*(j+1)≤T) (hj:j≤m)
    (hf:∀ l,f l<3) (hb:B.getD k 0<3) (hB:k<B.length) :
    iterate (tick b x) (cfgR b 2 i (2*j) k (packed T m f) B o) 2=
      cfgR b 2 i (2*(j+1)) k (packed T m f) B o := by
  change tick b x (tick b x (cfgR b 2 i (2*j) k (packed T m f) B o))=_
  rw [stepR b x 2 i (2*j) k _ B o (by decide) hi (packed_good _ _ _ hf _) hb hB,
    packed_header T m j f (by omega)]
  have hn:SourcePackedCells.header m j≠0:=by
    unfold SourcePackedCells.header
    split
    · decide
    · simp [hj]
  simp only [one,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,if_false,if_true,if_neg hn]
  rw [←packed_header T m j f (by omega),preserve T m (2*j) f (by omega)]
  rw [stepR b x 3 i (moveHead (2*j) 2) k _ B o (by decide) hi (packed_good _ _ _ hf _) hb hB]
  have hr:moveHead (2*j) 2≤T:=by unfold moveHead;omega
  simp only [one,show ¬(3:Nat)=0 by decide,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,if_false,if_true]
  rw [preserve T m _ f hr]
  have he:moveHead (moveHead (2*j) 2) 2=2*(j+1):=by unfold moveHead;omega
  rw [he]

theorem scan_all (b:Bool) (x:Bits) (T m i j k:Nat) (f:Nat→Nat) (B:List Nat) (o:Bits)
    (hi:i≤x.length+1) (hT:2*(m+1)≤T) (hj:j≤m+1)
    (hf:∀ l,f l<3) (hb:B.getD k 0<3) (hB:k<B.length) :
    iterate (tick b x) (cfgR b 2 i 0 k (packed T m f) B o) (2*j)=
      cfgR b 2 i (2*j) k (packed T m f) B o := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [show 2*(j+1)=2*j+2 by omega,iter_add,ih (by omega)]
    exact scan_one b x T m i j k f B o hi (by omega) (by omega) hf hb hB

theorem turn_right (b:Bool) (x:Bits) (T m i k:Nat) (f:Nat→Nat) (B:List Nat) (o:Bits)
    (hi:i≤x.length+1) (ht:2*(m+1)≤T)
    (hf:∀ l,f l<3) (hb:B.getD k 0<3) (hB:k<B.length) :
    tick b x (cfgR b 2 i (2*(m+1)) k (packed T m f) B o)=
      cfgR b 4 i (2*m+1) k (packed T m f) B o := by
  rw [stepR b x 2 i (2*(m+1)) k _ B o (by decide) hi (packed_good _ _ _ hf _) hb hB]
  have he:(packed T m f).getD (2*(m+1)) 0=0:=by
    rw [packed_header T m (m+1) f ht]
    simp [SourcePackedCells.header,show ¬m+1≤m by omega]
  rw [he]
  change cfgR b 4 i (moveHead (2*(m+1)) 0) k ((packed T m f).set (2*(m+1)) 0) B o=_
  rw [←he,preserve T m _ f ht]
  congr 1
  unfold moveHead
  omega

#print axioms one_legal
#print axioms stepR
#print axioms rewind_one
#print axioms rewind_all
#print axioms turn_origin
#print axioms scan_one
#print axioms scan_all
#print axioms turn_right
end ATG.PaperII.SourcePackedReset
