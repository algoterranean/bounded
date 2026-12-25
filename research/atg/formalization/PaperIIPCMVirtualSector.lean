import PaperIIPCMClockSplice

/-! Physical packed sector on a single trit tape. A sector begins with
flag 2, then a filler cell, followed by data pairs (head flag 0/1,
actual trit 0/1/2); the next sector's boundary is flag 2. All access
uses actual tape unit movements and actual current symbol. The
macro proof applies to any larger native control table with a
matching offset and therefore supports genuine serial linking. -/
namespace ATG.PaperII.PCMVirtualSector
open PaperI.Native PCMDecisionCounter
open PCMClockSplice (Good read_good set_good)
set_option maxHeartbeats 1000000
open PCMCutoff (iter iter_add iter_shift)

def flag (b j : Nat) : Nat := b+2*j+2
def cell (b j : Nat) : Nat := b+2*j+3
def stop (b L : Nat) : Nat := flag b (L+1)

structure Sector (A : List Nat) (b L h : Nat) (D : Nat→Nat) : Prop where
  head : h≤L
  room : stop b L<A.length
  left : A.getD b 0=2
  right : A.getD (stop b L) 0=2
  flags : ∀ j≤L, A.getD (flag b j) 0=(if j=h then 1 else 0)
  cells : ∀ j≤L, A.getD (cell b j) 0=D j
  good : Good A

theorem flag_lt_cell (b j : Nat) : flag b j<cell b j := by simp [flag,cell]
theorem cell_lt_next (b j : Nat) : cell b j<flag b (j+1) := by simp [flag,cell];omega
theorem distinct_cell_flag (b j k : Nat) : cell b j≠flag b k := by simp [flag,cell];omega
theorem distinct_flags (b j k : Nat) (h:j≠k) : flag b j≠flag b k := by simp [flag];omega
theorem distinct_cells (b j k : Nat) (h:j≠k) : cell b j≠cell b k := by simp [cell];omega

theorem readPos (A : List Nat) (b L h : Nat) (D : Nat→Nat) (H:Sector A b L h D) :
    D h<3 := by rw [←H.cells h H.head]; exact read_good _ _ H.good

def reader (s w : Nat) : Action :=
  if s=0 then ⟨1,1,w,2⟩
  else if s=1 then ⟨2,1,w,2⟩
  else if s=2 then ⟨if w=1 then 4 else 3,1,w,2⟩
  else if s=3 then ⟨2,1,w,2⟩
  else if s=4 then ⟨5+2*w,1,w,2⟩
  else if s=5 ∨ s=7 ∨ s=9 then
    if w=2 then ⟨11+(s-5)/2,1,w,1⟩ else ⟨s+1,1,w,2⟩
  else if s=6 ∨ s=8 ∨ s=10 then ⟨s-1,1,w,2⟩
  else ⟨s,1,w,1⟩

def shifted (o : Nat) (r : Action) : Action :=
  ⟨o+r.dest,r.inputMove,r.write,r.workMove⟩

structure ReaderAt (P : PCMDecisionCounter.Spec) (o : Nat) (bound : Nat := 11) : Prop where
  room : o+14≤P.q
  rules : ∀ p a w, p<bound → a<4 → w<3 →
    P.action (o+p) a w=shifted o (reader p w)

theorem reader_step (P : PCMDecisionCounter.Spec) (o : Nat) {bound : Nat} (R:ReaderAt P o bound)
    (F : Word) (T p x k : Nat) (A : List Nat) (hp:p<min bound 11)
    (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code P)) F (cfg T (o+p) x k A)=
      let r:=reader p (A.getD k 0)
      cfg T (o+r.dest) x (moveHead k r.workMove) A := by
  have hw:=read_good A k hA
  have hs:o+p<P.q:=by have:=R.room;omega
  rw [step_live _ _ _ _ _ _ _ hs hw,R.rules p _ _ (by omega) (inputSymbol_bound _ _) hw]
  have he : ∀ p w, p<11 → (reader p w).write=w ∧ (reader p w).inputMove=1 := by
    intro p w hp
    have hc : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [reader] <;> split <;> simp
  obtain ⟨hw',hi'⟩:=he p (A.getD k 0) (by omega)
  simp only [shifted,hw',hi',PCMRight.set_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem reader_start (P : PCMDecisionCounter.Spec) (o : Nat) (R:ReaderAt P o 4)
    (F : Word) (T x b : Nat) (A : List Nat) (hh:x≤F.length+1) (hA:Good A) :
    iter (step .decision (some (code P)) F) (cfg T o x b A) 2=
      cfg T (o+2) x (flag b 0) A := by
  have h0:=reader_step P o R F T 0 x b A (by decide) hh hA
  have h1:=reader_step P o R F T 1 x (b+1) A (by decide) hh hA
  simp [reader,moveHead] at h0 h1
  simp only [iter]
  rw [h0,h1]
  simp [flag]

theorem reader_seek (P : PCMDecisionCounter.Spec) (o : Nat) (R:ReaderAt P o 4)
    (F : Word) (T x b L h j : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) (hj:j≤h) :
    iter (step .decision (some (code P)) F) (cfg T (o+2) x (flag b 0) A) (2*j) =
      cfg T (o+2) x (flag b j) A := by
  induction j with
  | zero=>rfl
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,iter_add,ih (by omega)]
    have hw:A.getD (flag b j) 0=0:=by rw [H.flags j (by have:=H.head;omega),if_neg (by omega)]
    have h0:=reader_step P o R F T 2 x (flag b j) A (by decide) hh H.good
    rw [hw] at h0
    have h1:=reader_step P o R F T 3 x (cell b j) A (by decide) hh H.good
    simp [reader,moveHead,flag,cell] at h0 h1
    simp only [iter,flag]
    rw [h0,h1]
    congr 1

theorem reader_capture (P : PCMDecisionCounter.Spec) (o : Nat) (R:ReaderAt P o)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T (o+2) x (flag b h) A) 2=
      cfg T (o+(5+2*D h)) x (flag b (h+1)) A := by
  have hw:A.getD (flag b h) 0=1:=by rw [H.flags h H.head,if_pos rfl]
  have hd:=H.cells h H.head
  have h0:=reader_step P o R F T 2 x (flag b h) A (by decide) hh H.good
  rw [hw] at h0
  have h1:=reader_step P o R F T 4 x (cell b h) A (by decide) hh H.good
  rw [hd] at h1
  simp [reader,moveHead,flag,cell] at h0 h1
  simp only [iter,flag]
  rw [h0,h1]
  congr 1

theorem reader_tail (P : PCMDecisionCounter.Spec) (o : Nat) (R:ReaderAt P o)
    (F : Word) (T x b L h j : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) (hj:h+j≤L) :
    iter (step .decision (some (code P)) F)
      (cfg T (o+(5+2*D h)) x (flag b (h+1)) A) (2*j)=
      cfg T (o+(5+2*D h)) x (flag b (h+1+j)) A := by
  have hd:=readPos A b L h D H
  induction j with
  | zero=>simp [iter]
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,iter_add,ih (by omega)]
    have hw:A.getD (flag b (h+1+j)) 0=0:=by rw [H.flags _ (by omega),if_neg (by omega)]
    have h0:=reader_step P o R F T (5+2*D h) x (flag b (h+1+j)) A (by omega) hh H.good
    rw [hw] at h0
    have h1:=reader_step P o R F T (6+2*D h) x (cell b (h+1+j)) A (by omega) hh H.good
    have hcases:D h=0 ∨ D h=1 ∨ D h=2:=by omega
    rcases hcases with hd'|hd'|hd' <;> rw [hd'] at h0 h1 ⊢ <;>
      simp [reader,moveHead,flag,cell] at h0 h1 ⊢ <;> simp only [iter] <;> rw [h0,h1] <;> congr 1

theorem reader_done (P : PCMDecisionCounter.Spec) (o : Nat) (R:ReaderAt P o)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) :
    step .decision (some (code P)) F (cfg T (o+(5+2*D h)) x (stop b L) A)=
      cfg T (o+(11+D h)) x (stop b L) A := by
  have hd:=readPos A b L h D H
  have he:=reader_step P o R F T (5+2*D h) x (stop b L) A (by omega) hh H.good
  rw [H.right] at he
  have hcases:D h=0 ∨ D h=1 ∨ D h=2:=by omega
  rcases hcases with hv|hv|hv <;> rw [hv] at he ⊢ <;> simpa [reader,moveHead] using he

/-- Exact read of selected virtual head cell, no tape modification,
with the physical head now at the next sector boundary. -/
theorem readSector (P : PCMDecisionCounter.Spec) (o : Nat) (R:ReaderAt P o)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T o x b A) (2*L+5) =
      cfg T (o+(11+D h)) x (stop b L) A := by
  let f:=step .decision (some (code P)) F
  let c:=cfg T o x b A
  have hhead:=H.head
  have R4 : ReaderAt P o 4 := ⟨R.room,fun p a w hp ha hw=>R.rules p a w (by omega) ha hw⟩
  have h0:=reader_start P o R4 F T x b A hh H.good
  have h1:=reader_seek P o R4 F T x b L h h A D H hh (by omega)
  have h2:=reader_capture P o R F T x b L h A D H hh
  have h3:=reader_tail P o R F T x b L h (L-h) A D H hh (by omega)
  have h4:=reader_done P o R F T x b L h A D H hh
  have hstage1 : iter f c (2+2*h)=cfg T (o+2) x (flag b h) A := by
    rw [iter_add f c 2 (2*h),h0];exact h1
  have hstage2 : iter f c ((2+2*h)+2)=cfg T (o+(5+2*D h)) x (flag b (h+1)) A := by
    rw [iter_add f c (2+2*h) 2,hstage1];exact h2
  have hstage3 : iter f c (((2+2*h)+2)+2*(L-h))=cfg T (o+(5+2*D h)) x (stop b L) A := by
    rw [iter_add f c ((2+2*h)+2) (2*(L-h)),hstage2]
    simpa [stop,show h+1+(L-h)=L+1 by omega] using h3
  change iter f c _=_
  rw [show 2*L+5=(((2+2*h)+2)+2*(L-h))+1 by omega,iter,hstage3]
  exact h4

def update (D : Nat→Nat) (h w : Nat) : Nat→Nat :=
  fun j=>if j=h then w else D j

theorem setD_same (A : List Nat) (i w : Nat) (hi:i<A.length) :
    (A.set i w).getD i 0=w := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_set_self hi]

theorem setD_ne (A : List Nat) (i j w : Nat) (hi:i≠j) :
    (A.set i w).getD j 0=A.getD j 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_set_ne hi]

theorem write_data (A : List Nat) (b L h w : Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hw:w<3) :
    Sector (A.set (cell b h) w) b L h (update D h w) := by
  refine ⟨H.head,by simpa using H.room,?_,?_,?_,?_,set_good A _ _ H.good hw⟩
  · rw [setD_ne _ _ _ _ (by simp [cell];omega),H.left]
  · unfold stop
    rw [setD_ne _ _ _ _ (distinct_cell_flag _ _ _)]
    exact H.right
  · intro j hj; rw [setD_ne _ _ _ _ (distinct_cell_flag _ _ _),H.flags j hj]
  · intro j hj
    unfold update
    by_cases he:j=h
    · subst j
      rw [if_pos rfl,setD_same _ _ _ (by have:=H.room;have:=H.head;unfold stop flag cell at *;omega)]
    · rw [if_neg he,setD_ne _ _ _ _ (distinct_cells _ _ _ (Ne.symm he)),H.cells j hj]

theorem move_marker (A : List Nat) (b L h k : Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hk:k≤L) (_hne:h≠k) :
    Sector ((A.set (flag b h) 0).set (flag b k) 1) b L k D := by
  refine ⟨hk,by simpa using H.room,?_,?_,?_,?_,set_good _ _ _ (set_good A _ _ H.good (by decide)) (by decide)⟩
  · rw [setD_ne _ _ _ _ (by simp [flag];omega),setD_ne _ _ _ _ (by simp [flag];omega),H.left]
  · unfold stop
    rw [setD_ne _ _ _ _ (distinct_flags _ _ _ (by omega)),
      setD_ne _ _ _ _ (distinct_flags _ _ _ (by have:=H.head;omega))]
    exact H.right
  · intro j hj
    by_cases he:j=k
    · subst j
      rw [if_pos rfl,setD_same _ _ _ (by simp;have:=H.room;unfold stop flag at *;omega)]
    · rw [if_neg he,setD_ne _ _ _ _ (distinct_flags _ _ _ (Ne.symm he))]
      by_cases hh:j=h
      · subst j
        rw [setD_same _ _ _ (by have:=H.room;have:=H.head;unfold stop flag at *;omega)]
      · rw [setD_ne _ _ _ _ (distinct_flags _ _ _ (Ne.symm hh)),H.flags j hj,if_neg hh]
  · intro j hj
    rw [setD_ne _ _ _ _ (Ne.symm (distinct_cell_flag _ _ _)),
      setD_ne _ _ _ _ (Ne.symm (distinct_cell_flag _ _ _)),H.cells j hj]

theorem move_marker_reverse (A : List Nat) (b L h k : Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hk:k≤L) (hne:h≠k) :
    Sector ((A.set (flag b k) 1).set (flag b h) 0) b L k D := by
  rw [List.set_comm 1 0 (distinct_flags _ _ _ (Ne.symm hne))]
  exact move_marker _ _ _ _ _ _ H hk hne

def writer (w dir p z : Nat) : Action :=
  if p<4 then reader p z
  else if p=4 then ⟨5,1,w,0⟩
  else if p=5 then
    if dir=0 then ⟨10,1,z,0⟩
    else if dir=1 then ⟨6,1,z,2⟩
    else ⟨8,1,0,2⟩
  else if p=6 then ⟨7,1,z,2⟩
  else if p=7 then if z=2 then ⟨15,1,z,1⟩ else ⟨14,1,z,2⟩
  else if p=8 then ⟨9,1,z,2⟩
  else if p=9 then ⟨6,1,1,2⟩
  else if p=10 then ⟨11,1,z,0⟩
  else if p=11 then if z=2 then ⟨12,1,z,2⟩ else ⟨16,1,1,2⟩
  else if p=12 then ⟨13,1,z,2⟩
  else if p=13 then ⟨6,1,z,2⟩
  else if p=14 then ⟨7,1,z,2⟩
  else if p=16 then ⟨17,1,z,2⟩
  else if p=17 then ⟨6,1,0,2⟩
  else ⟨p,1,z,1⟩

structure WriterAt (P : PCMDecisionCounter.Spec) (o w dir : Nat) : Prop where
  room : o+18≤P.q
  rules : ∀ p a z, p<18 → p≠15 → a<4 → z<3 →
    P.action (o+p) a z=shifted o (writer w dir p z)

theorem writer_reader (P : PCMDecisionCounter.Spec) (o w dir : Nat) (R:WriterAt P o w dir) :
    ReaderAt P o 4 := by
  refine ⟨by have:=R.room;omega,?_⟩
  intro p a z hp ha hz
  rw [R.rules p a z (by omega) (by omega) ha hz]
  simp [writer,hp]

theorem writer_step (P : PCMDecisionCounter.Spec) (o w dir : Nat) (R:WriterAt P o w dir)
    (F : Word) (T p x k : Nat) (A : List Nat) (hp:p<18)
    (hh:x≤F.length+1) (hA:Good A) (hnot:p≠15) :
    step .decision (some (code P)) F (cfg T (o+p) x k A)=
      let r:=writer w dir p (A.getD k 0)
      cfg T (o+r.dest) x (moveHead k r.workMove) (A.set k r.write) := by
  have hw:=read_good A k hA
  have hs:o+p<P.q:=by have:=R.room;omega
  rw [step_live _ _ _ _ _ _ _ hs hw,R.rules p _ _ hp hnot (inputSymbol_bound _ _) hw]
  have he : ∀ p z, p<18 → (writer w dir p z).inputMove=1 := by
    intro p z hp
    have hc : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [writer,reader] <;> try (split <;> simp)
    all_goals by_cases h0:dir=0 <;> by_cases h1:dir=1 <;> simp [h0,h1]
  simp only [shifted,he p _ hp]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

-- First two physical steps at selected head: seek state reads actual
-- marker, then write its actual adjacent symbol; return to head flag.
theorem writer_data (P : PCMDecisionCounter.Spec) (o w dir : Nat) (R:WriterAt P o w dir)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T (o+2) x (flag b h) A) 2=
      cfg T (o+5) x (flag b h) (A.set (cell b h) w) := by
  have h0:=writer_step P o w dir R F T 2 x (flag b h) A (by decide) hh H.good (by decide)
  have hw' : A.getD (flag b h) 0=1 := by rw [H.flags h H.head,if_pos rfl]
  rw [hw'] at h0
  have hset:A.set (flag b h) 1=A:=
    (congrArg (fun i=>A.set (flag b h) i) hw'.symm).trans (PCMRight.set_same _ _)
  have h1:=writer_step P o w dir R F T 4 x (cell b h) A (by decide) hh H.good (by decide)
  simp only [writer,reader] at h0
  simp [moveHead] at h0
  rw [hset] at h0
  simp [writer,moveHead,cell] at h1
  simp only [flag] at h0
  simp only [iter,flag]
  rw [h0,h1]
  congr 1

-- Tail scan starts at flag j past the current selected head (or equal
-- to the next boundary). It never changes any trit.
theorem writer_tail (P : PCMDecisionCounter.Spec) (o w dir : Nat) (R:WriterAt P o w dir)
    (F : Word) (T x b L h j n : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) (hj:h<j) (hn:j+n≤L+1) :
    iter (step .decision (some (code P)) F) (cfg T (o+7) x (flag b j) A) (2*n)=
      cfg T (o+7) x (flag b (j+n)) A := by
  induction n with
  | zero=>simp [iter]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,iter_add,ih (by omega)]
    have h0:=writer_step P o w dir R F T 7 x (flag b (j+n)) A (by decide) hh H.good (by decide)
    have hw0:A.getD (flag b (j+n)) 0=0:=by rw [H.flags _ (by omega),if_neg (by omega)]
    rw [hw0] at h0
    have hs:A.set (flag b (j+n)) 0=A:=
      (congrArg (fun i=>A.set (flag b (j+n)) i) hw0.symm).trans (PCMRight.set_same _ _)
    have h1:=writer_step P o w dir R F T 14 x (cell b (j+n)) A (by decide) hh H.good (by decide)
    change step .decision (some (code P)) F (cfg T (o+7) x (flag b (j+n)) A)=
      cfg T (o+14) x (moveHead (flag b (j+n)) 2) (A.set (flag b (j+n)) 0) at h0
    rw [hs] at h0
    simp [moveHead,flag] at h0
    simp [writer,moveHead,cell] at h1
    simp only [iter,flag]
    rw [h0,h1]
    congr 1

theorem writer_done (P : PCMDecisionCounter.Spec) (o w dir : Nat) (R:WriterAt P o w dir)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) :
    step .decision (some (code P)) F (cfg T (o+7) x (stop b L) A)=
      cfg T (o+15) x (stop b L) A := by
  have he:=writer_step P o w dir R F T 7 x (stop b L) A (by decide) hh H.good (by decide)
  rw [H.right] at he
  have hs:A.set (stop b L) 2=A:=
    (congrArg (fun i=>A.set (stop b L) i) H.right.symm).trans (PCMRight.set_same _ _)
  simpa [writer,moveHead,hs] using he

theorem writer_stay (P : PCMDecisionCounter.Spec) (o w : Nat) (R:WriterAt P o w 1)
    (F : Word) (T x b h : Nat) (A : List Nat) (hh:x≤F.length+1) (hA:Good A) :
    iter (step .decision (some (code P)) F) (cfg T (o+5) x (flag b h) A) 2=
      cfg T (o+7) x (flag b (h+1)) A := by
  have h0:=writer_step P o w 1 R F T 5 x (flag b h) A (by decide) hh hA (by decide)
  have h1:=writer_step P o w 1 R F T 6 x (cell b h) A (by decide) hh hA (by decide)
  simp [writer,moveHead,flag] at h0
  simp [writer,moveHead,cell] at h1
  simp only [iter,flag]
  rw [h0,h1]; congr 1

theorem writer_right (P : PCMDecisionCounter.Spec) (o w : Nat) (R:WriterAt P o w 2)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) (_hL:h<L) :
    iter (step .decision (some (code P)) F) (cfg T (o+5) x (flag b h) A) 4=
      cfg T (o+7) x (flag b (h+2)) ((A.set (flag b h) 0).set (flag b (h+1)) 1) := by
  let A0:=A.set (flag b h) 0
  let A1:=A0.set (flag b (h+1)) 1
  have g0:Good A0:=set_good _ _ _ H.good (by decide)
  have g1:Good A1:=set_good _ _ _ g0 (by decide)
  have h0:=writer_step P o w 2 R F T 5 x (flag b h) A (by decide) hh H.good (by decide)
  have h1:=writer_step P o w 2 R F T 8 x (cell b h) A0 (by decide) hh g0 (by decide)
  have h2:=writer_step P o w 2 R F T 9 x (flag b (h+1)) A0 (by decide) hh g0 (by decide)
  have h3:=writer_step P o w 2 R F T 6 x (cell b (h+1)) A1 (by decide) hh g1 (by decide)
  have e0 : step .decision (some (code P)) F (cfg T (o+5) x (flag b h) A)=
      cfg T (o+8) x (cell b h) A0 := by simpa [writer,moveHead,flag,cell,A0] using h0
  have e1 : step .decision (some (code P)) F (cfg T (o+8) x (cell b h) A0)=
      cfg T (o+9) x (flag b (h+1)) A0 := by
    simpa [writer,moveHead,flag,cell,show b+2*h+4=b+2*(h+1)+2 by omega] using h1
  have e2 : step .decision (some (code P)) F (cfg T (o+9) x (flag b (h+1)) A0)=
      cfg T (o+6) x (cell b (h+1)) A1 := by simpa [writer,moveHead,flag,cell,A1] using h2
  have e3 : step .decision (some (code P)) F (cfg T (o+6) x (cell b (h+1)) A1)=
      cfg T (o+7) x (flag b (h+2)) A1 := by
    simpa [writer,moveHead,flag,cell,show b+2*(h+1)+4=b+2*(h+2)+2 by omega] using h3
  simp only [iter]
  rw [e0,e1,e2,e3]

theorem writer_left_clamp (P : PCMDecisionCounter.Spec) (o w : Nat) (R:WriterAt P o w 0)
    (F : Word) (T x b L : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L 0 D) (hh:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T (o+5) x (flag b 0) A) 6=
      cfg T (o+7) x (flag b 1) A := by
  have h0:=writer_step P o w 0 R F T 5 x (b+2) A (by decide) hh H.good (by decide)
  have h1:=writer_step P o w 0 R F T 10 x (b+1) A (by decide) hh H.good (by decide)
  have h2:=writer_step P o w 0 R F T 11 x b A (by decide) hh H.good (by decide)
  have h3:=writer_step P o w 0 R F T 12 x (b+1) A (by decide) hh H.good (by decide)
  have h4:=writer_step P o w 0 R F T 13 x (b+2) A (by decide) hh H.good (by decide)
  have h5:=writer_step P o w 0 R F T 6 x (b+3) A (by decide) hh H.good (by decide)
  rw [H.left] at h2
  have hs:A.set b 2=A:=(congrArg (fun v=>A.set b v) H.left.symm).trans (PCMRight.set_same _ _)
  change step .decision (some (code P)) F (cfg T (o+11) x b A)=
      cfg T (o+12) x (moveHead b 2) (A.set b 2) at h2
  rw [hs] at h2
  simp [writer,moveHead] at h0 h1 h2 h3 h4 h5
  simp only [iter,flag]
  rw [h0,h1,h2,h3,h4,h5]

theorem writer_left (P : PCMDecisionCounter.Spec) (o w : Nat) (R:WriterAt P o w 0)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) (hp:0<h) :
    iter (step .decision (some (code P)) F) (cfg T (o+5) x (flag b h) A) 6=
      cfg T (o+7) x (flag b (h+1)) ((A.set (flag b (h-1)) 1).set (flag b h) 0) := by
  let A0:=A.set (flag b (h-1)) 1
  let A1:=A0.set (flag b h) 0
  have g0:Good A0:=set_good _ _ _ H.good (by decide)
  have g1:Good A1:=set_good _ _ _ g0 (by decide)
  have h0:=writer_step P o w 0 R F T 5 x (flag b h) A (by decide) hh H.good (by decide)
  have h1:=writer_step P o w 0 R F T 10 x (cell b (h-1)) A (by decide) hh H.good (by decide)
  have h2:=writer_step P o w 0 R F T 11 x (flag b (h-1)) A (by decide) hh H.good (by decide)
  have h3:=writer_step P o w 0 R F T 16 x (cell b (h-1)) A0 (by decide) hh g0 (by decide)
  have h4:=writer_step P o w 0 R F T 17 x (flag b h) A0 (by decide) hh g0 (by decide)
  have h5:=writer_step P o w 0 R F T 6 x (cell b h) A1 (by decide) hh g1 (by decide)
  have hn:A.getD (flag b (h-1)) 0=0:=by rw [H.flags _ (by have:=H.head;omega),if_neg (by omega)]
  rw [hn] at h2
  have e0 : step .decision (some (code P)) F (cfg T (o+5) x (flag b h) A)=
      cfg T (o+10) x (cell b (h-1)) A := by
    simpa [writer,moveHead,flag,cell,show b+2*h+2-1=b+2*(h-1)+3 by omega] using h0
  have e1 : step .decision (some (code P)) F (cfg T (o+10) x (cell b (h-1)) A)=
      cfg T (o+11) x (flag b (h-1)) A := by simpa [writer,moveHead,flag,cell] using h1
  have e2 : step .decision (some (code P)) F (cfg T (o+11) x (flag b (h-1)) A)=
      cfg T (o+16) x (cell b (h-1)) A0 := by simpa [writer,moveHead,flag,cell,A0] using h2
  have e3 : step .decision (some (code P)) F (cfg T (o+16) x (cell b (h-1)) A0)=
      cfg T (o+17) x (flag b h) A0 := by
    simpa [writer,moveHead,flag,cell,show b+2*(h-1)+4=b+2*h+2 by omega] using h3
  have e4 : step .decision (some (code P)) F (cfg T (o+17) x (flag b h) A0)=
      cfg T (o+6) x (cell b h) A1 := by simpa [writer,moveHead,flag,cell,A1] using h4
  have e5 : step .decision (some (code P)) F (cfg T (o+6) x (cell b h) A1)=
      cfg T (o+7) x (flag b (h+1)) A1 := by
    simpa [writer,moveHead,flag,cell,show b+2*h+4=b+2*(h+1)+2 by omega] using h5
  simp only [iter]
  rw [e0,e1,e2,e3,e4,e5]

def edited (A : List Nat) (b h w dir : Nat) : List Nat :=
  let B:=A.set (cell b h) w
  if dir=0 ∧ 0<h then (B.set (flag b (h-1)) 1).set (flag b h) 0
  else if dir=2 then (B.set (flag b h) 0).set (flag b (h+1)) 1
  else B

theorem edited_sector (A : List Nat) (b L h w dir : Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hw:w<3) (hd:dir<3) (hn:moveHead h dir≤L) :
    Sector (edited A b h w dir) b L (moveHead h dir) (update D h w) := by
  have HB:=write_data A b L h w D H hw
  have hc:dir=0 ∨ dir=1 ∨ dir=2:=by omega
  rcases hc with rfl|rfl|rfl
  · by_cases hh:0<h
    · simp [edited,hh,moveHead]
      exact move_marker_reverse _ _ _ _ _ _ HB (by have:=H.head;omega) (by omega)
    · have he:h=0:=by omega
      subst h
      simpa [edited,moveHead] using HB
  · simpa [edited,moveHead] using HB
  · have hk:h+1≤L:=by simpa [moveHead] using hn
    simpa [edited,moveHead] using move_marker _ _ _ _ _ _ HB hk (by omega)

theorem edited_frame (A : List Nat) (b L h w dir j : Nat)
    (hh:h≤L) (hd:dir<3) (hn:moveHead h dir≤L)
    (hj:j≤b ∨ stop b L≤j) :
    (edited A b h w dir).getD j 0=A.getD j 0 := by
  have hc : cell b h≠j := by unfold cell stop flag at *;omega
  have hf : flag b h≠j := by simp only [flag,stop] at *;omega
  have hcdir:dir=0 ∨ dir=1 ∨ dir=2:=by omega
  rcases hcdir with rfl|rfl|rfl
  · by_cases hp:0<h
    · have hk : flag b (h-1)≠j := by simp only [stop,flag] at *;omega
      unfold edited
      simp only [true_and,if_pos hp]
      rw [setD_ne _ _ _ _ hf,setD_ne _ _ _ _ hk,setD_ne _ _ _ _ hc]
    · unfold edited
      simp only [true_and,if_neg hp,show ¬0=2 by decide,if_false]
      exact setD_ne _ _ _ _ hc
  · change (A.set (cell b h) w).getD j 0=A.getD j 0
    exact setD_ne _ _ _ _ hc
  · have hk : flag b (h+1)≠j := by simp only [stop,flag,moveHead] at *;omega
    change ((A.set (cell b h) w).set (flag b h) 0 |>.set (flag b (h+1)) 1).getD j 0=A.getD j 0
    rw [setD_ne _ _ _ _ hk,setD_ne _ _ _ _ hf,setD_ne _ _ _ _ hc]

theorem writer_finish (P : PCMDecisionCounter.Spec) (o w dir : Nat) (R:WriterAt P o w dir)
    (F : Word) (T x b L h j : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) (hj:h<j) (hL:j≤L+1) :
    iter (step .decision (some (code P)) F) (cfg T (o+7) x (flag b j) A) (2*(L+1-j)+1)=
      cfg T (o+15) x (stop b L) A := by
  have ht:=writer_tail P o w dir R F T x b L h j (L+1-j) A D H hh hj (by omega)
  rw [iter,ht,show j+(L+1-j)=L+1 by omega]
  exact writer_done _ _ _ _ R _ _ _ _ _ _ _ _ H hh

theorem writer_local (P : PCMDecisionCounter.Spec) (o w dir : Nat) (R:WriterAt P o w dir)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) (hw:w<3) (hd:dir<3)
    (hn:moveHead h dir≤L) :
    ∃ t, t≤2*(L-h)+7 ∧ iter (step .decision (some (code P)) F)
      (cfg T (o+5) x (flag b h) (A.set (cell b h) w)) t=
      cfg T (o+15) x (stop b L) (edited A b h w dir) := by
  let f:=step .decision (some (code P)) F
  let B:=A.set (cell b h) w
  let c:=cfg T (o+5) x (flag b h) B
  have HB:Sector B b L h (update D h w):=write_data _ _ _ _ _ _ H hw
  have HE:=edited_sector A b L h w dir D H hw hd hn
  have hc:dir=0 ∨ dir=1 ∨ dir=2:=by omega
  have hhead:=H.head
  rcases hc with rfl|rfl|rfl
  · by_cases hp:0<h
    · have hmove:=writer_left P o w R F T x b L h B (update D h w) HB hh hp
      have hmove' : iter f c 6=cfg T (o+7) x (flag b (h+1)) (edited A b h w 0) := by
        simpa [f,c,B,edited,hp] using hmove
      have hfinish:=writer_finish P o w 0 R F T x b L (moveHead h 0) (h+1)
        (edited A b h w 0) (update D h w) HE hh (by simp [moveHead];omega) (by omega)
      refine ⟨6+(2*(L+1-(h+1))+1),by omega,?_⟩
      change iter f c _=_
      rw [iter_add f c 6 _,hmove'];exact hfinish
    · have he:h=0:=by omega
      subst h
      have hmove:=writer_left_clamp P o w R F T x b L B (update D 0 w) HB hh
      have hmove' : iter f c 6=cfg T (o+7) x (flag b 1) (edited A b 0 w 0) := by
        simpa [f,c,B,edited] using hmove
      have hfinish:=writer_finish P o w 0 R F T x b L (moveHead 0 0) 1
        (edited A b 0 w 0) (update D 0 w) HE hh (by decide) (by omega)
      refine ⟨6+(2*(L+1-1)+1),by omega,?_⟩
      change iter f c _=_
      rw [iter_add f c 6 _,hmove'];exact hfinish
  · have hmove:=writer_stay P o w R F T x b h B hh HB.good
    have hmove' : iter f c 2=cfg T (o+7) x (flag b (h+1)) (edited A b h w 1) := by
      simpa [f,c,B,edited] using hmove
    have hfinish:=writer_finish P o w 1 R F T x b L (moveHead h 1) (h+1)
      (edited A b h w 1) (update D h w) HE hh (by simp [moveHead]) (by omega)
    refine ⟨2+(2*(L+1-(h+1))+1),by omega,?_⟩
    change iter f c _=_
    rw [iter_add f c 2 _,hmove'];exact hfinish
  · have hp:h<L:=by simp [moveHead] at hn;omega
    have hmove:=writer_right P o w R F T x b L h B (update D h w) HB hh hp
    have hmove' : iter f c 4=cfg T (o+7) x (flag b (h+2)) (edited A b h w 2) := by
      simpa [f,c,B,edited] using hmove
    have hfinish:=writer_finish P o w 2 R F T x b L (moveHead h 2) (h+2)
      (edited A b h w 2) (update D h w) HE hh (by simp [moveHead]) (by omega)
    refine ⟨4+(2*(L+1-(h+2))+1),by omega,?_⟩
    change iter f c _=_
    rw [iter_add f c 4 _,hmove'];exact hfinish

/-- Exact virtual tape native write/move macro. Physical head advances
to the adjacent sector boundary. The returned logical tape is updated
only at old selected head and its marker moved exactly by native rule.
The elapsed bound is linear in sector capacity, not in ambient tape. -/
theorem writeSector (P : PCMDecisionCounter.Spec) (o w dir : Nat) (R:WriterAt P o w dir)
    (F : Word) (T x b L h : Nat) (A : List Nat) (D : Nat→Nat)
    (H:Sector A b L h D) (hh:x≤F.length+1) (hw:w<3) (hd:dir<3)
    (hn:moveHead h dir≤L) :
    ∃ t, t≤2*L+11 ∧
      iter (step .decision (some (code P)) F) (cfg T o x b A) t=
        cfg T (o+15) x (stop b L) (edited A b h w dir) ∧
      Sector (edited A b h w dir) b L (moveHead h dir) (update D h w) ∧
      (∀ j, j≤b ∨ stop b L≤j → (edited A b h w dir).getD j 0=A.getD j 0) := by
  let f:=step .decision (some (code P)) F
  let c:=cfg T o x b A
  have RR:=writer_reader P o w dir R
  have h0:=reader_start P o RR F T x b A hh H.good
  have h1:=reader_seek P o RR F T x b L h h A D H hh (by omega)
  have h2:=writer_data P o w dir R F T x b L h A D H hh
  obtain ⟨t,ht,hr⟩:=writer_local P o w dir R F T x b L h A D H hh hw hd hn
  have Hhead:=H.head
  refine ⟨2+2*h+2+t,by omega,?_,edited_sector _ _ _ _ _ _ _ H hw hd hn,
    fun j hj=>edited_frame _ _ _ _ _ _ _ Hhead hd hn hj⟩
  have he1 : iter f c (2+2*h)=cfg T (o+2) x (flag b h) A := by
    rw [iter_add f c 2 (2*h),h0];exact h1
  have he2 : iter f c (2+2*h+2)=cfg T (o+5) x (flag b h) (A.set (cell b h) w) := by
    rw [iter_add f c (2+2*h) 2,he1];exact h2
  change iter f c _=_
  rw [iter_add f c (2+2*h+2) t,he2];exact hr

#print axioms readSector
#print axioms write_data
#print axioms move_marker
#print axioms writer_data
#print axioms writer_tail
#print axioms writer_stay
#print axioms writer_right
#print axioms writer_left_clamp
#print axioms writer_left
#print axioms edited_sector
#print axioms edited_frame
#print axioms writeSector
end ATG.PaperII.PCMVirtualSector
