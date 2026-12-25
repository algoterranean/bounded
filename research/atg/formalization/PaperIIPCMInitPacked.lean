import PaperIIPCMSimulatedPrefix

/-! Actual initialization of five blank virtual source sectors, using a
real unary clock tape as the length ruler and a second real blank tape
for the encoding. Each timer mark appends two blank cells; the timer
is rewound without erasure between the five literal sectors. -/
namespace ATG.PaperII.PCMInitPacked
open PaperI.Native PCMDecisionTwin PCMVirtualSector
open PCMFiveSector (Packed offset adjacent)
open PCMClockSplice (Good zeroTape zero_good set_good read_good tape_good)
open PCMRight (tape tape_read)
open PCMCutoff (iter iter_add iter_shift)

def blankPack (T L : Nat) : Nat→List Nat
  | 0 => (zeroTape T).set 0 2
  | i+1 => ((blankPack T L i).set (flag (offset 0 L i) 0) 1).set (offset 0 L (i+1)) 2

theorem length_eq (T L i : Nat) : (blankPack T L i).length=T+1 := by
  induction i with
  | zero=>simp [blankPack,zeroTape]
  | succ i ih=>simp [blankPack,ih]

theorem good (T L i : Nat) : Good (blankPack T L i) := by
  induction i with
  | zero=>exact set_good _ _ _ (zero_good T) (by decide)
  | succ i ih=>exact set_good _ _ _ (set_good _ _ _ ih (by decide)) (by decide)

theorem zero_after (T L i j : Nat) (hj:offset 0 L i<j) :
    (blankPack T L i).getD j 0=0 := by
  induction i with
  | zero=>
    simp only [blankPack,offset,Nat.zero_mul,Nat.zero_add] at hj ⊢
    rw [setD_ne _ _ _ _ (by omega)]
    simp [zeroTape]
  | succ i ih =>
    have hb : offset 0 L i<offset 0 L (i+1):=by unfold offset;rw [Nat.add_mul,Nat.one_mul];omega
    have hk : flag (offset 0 L i) 0≠j := by
      have he:=adjacent 0 L i
      unfold stop flag at he
      unfold flag
      omega
    rw [blankPack,setD_ne _ _ _ _ (by omega),setD_ne _ _ _ _ hk,ih (hb.trans hj)]

theorem boundary (T L i : Nat) (h:offset 0 L i≤T) :
    (blankPack T L i).getD (offset 0 L i) 0=2 := by
  cases i with
  | zero=>
    rw [blankPack,show offset 0 L 0=0 by simp [offset]]
    rw [setD_same _ _ _ (by simp [zeroTape])]
  | succ i=>rw [blankPack,setD_same _ _ _ (by simp [length_eq];omega)]

theorem packed_partial (T L i : Nat) (h:offset 0 L i≤T) :
    ∀ j < i,Sector (blankPack T L i) (offset 0 L j) L 0 (fun _=>0) := by
  induction i with
  | zero=>intro j hj;omega
  | succ i ih =>
    intro j hj
    have hB:offset 0 L i<offset 0 L (i+1):=by unfold offset;rw [Nat.add_mul,Nat.one_mul];omega
    by_cases he:j=i
    · subst j
      let B:=blankPack T L i
      let b:=offset 0 L i
      let C:=B.set (flag b 0) 1
      have hb:stop b L=offset 0 L (i+1):=adjacent _ _ _
      refine ⟨by omega,?_,?_,?_,?_,?_,good _ _ _⟩
      · rw [hb,length_eq];omega
      · change (C.set (offset 0 L (i+1)) 2).getD b 0=2
        rw [setD_ne _ _ _ _ (by omega)]
        unfold C
        rw [setD_ne _ _ _ _ (by unfold flag;omega)]
        exact boundary _ _ _ (by omega)
      · change (C.set (offset 0 L (i+1)) 2).getD (stop b L) 0=2
        rw [hb,setD_same _ _ _ (by simp [C,B,length_eq];omega)]
      · intro k hk
        change (C.set (offset 0 L (i+1)) 2).getD (flag b k) 0=_
        rw [setD_ne _ _ _ _ (by rw [←hb];unfold stop flag;omega)]
        unfold C
        by_cases hz:k=0
        · subst k
          rw [if_pos rfl,setD_same _ _ _ (by simp [B,length_eq];unfold flag; unfold stop flag at hb;omega)]
        · rw [if_neg hz,setD_ne _ _ _ _ (distinct_flags _ _ _ (Ne.symm hz))]
          exact zero_after _ _ _ _ (by unfold flag;omega)
      · intro k hk
        change (C.set (offset 0 L (i+1)) 2).getD (cell b k) 0=0
        rw [setD_ne _ _ _ _ (by rw [←hb];unfold stop flag cell;omega)]
        unfold C
        rw [setD_ne _ _ _ _ (Ne.symm (distinct_cell_flag _ _ _))]
        exact zero_after _ _ _ _ (by unfold cell;omega)
    · have S:=ih (by omega) j (by omega)
      have hmul:=Nat.mul_le_mul_right (2*L+4) (show j + 1 ≤ i by omega)
      have hend:stop (offset 0 L j) L≤offset 0 L i:=by rw [adjacent];simpa [offset] using hmul
      let B:=blankPack T L i
      let C:=B.set (flag (offset 0 L i) 0) 1
      have fr:∀ k,k≤stop (offset 0 L j) L→(C.set (offset 0 L (i+1)) 2).getD k 0=B.getD k 0:=by
        intro k hk
        rw [setD_ne _ _ _ _ (by omega)]
        unfold C
        rw [setD_ne _ _ _ _ (by unfold flag;omega)]
      refine ⟨S.head,by rw [length_eq];have:=S.room;rw [length_eq] at this;exact this,?_,?_,?_,?_,good _ _ _⟩
      · rw [blankPack,show ((blankPack T L i).set (flag (offset 0 L i) 0) 1)=C from rfl,
          fr _ (by unfold stop flag;omega)]
        exact S.left
      · rw [blankPack,show ((blankPack T L i).set (flag (offset 0 L i) 0) 1)=C from rfl,fr _ (by omega)]
        exact S.right
      · intro k hk
        rw [blankPack,show ((blankPack T L i).set (flag (offset 0 L i) 0) 1)=C from rfl,fr _ (by unfold stop flag;omega)]
        exact S.flags _ hk
      · intro k hk
        rw [blankPack,show ((blankPack T L i).set (flag (offset 0 L i) 0) 1)=C from rfl,fr _ (by unfold stop flag cell;omega)]
        exact S.cells _ hk

def base (i p : Nat) := 1+8*i+p

def action (s _a w v : Nat) : PCMDecisionTwin.Action :=
  if s=0 then ⟨base 0 0,1,2,1,v,1⟩
  else
    let i:=(s-1)/8
    let p:=(s-1)%8
    if p=0 then ⟨base i 1,1,w,2,v,1⟩
    else if p=1 then ⟨base i 2,1,w,2,v,1⟩
    else if p=2 then ⟨base i 3,1,1,2,v,1⟩
    else if p=3 then ⟨base i 4,1,w,2,v,1⟩
    else if p=4 then
      if v=1 then ⟨base i 5,1,w,2,v,1⟩
      else ⟨base i 6,1,2,1,v,0⟩
    else if p=5 then ⟨base i 4,1,w,2,v,2⟩
    else if p=6 then
      if v=2 then ⟨base (i+1) 0,1,w,1,v,2⟩
      else ⟨base i 6,1,w,1,v,0⟩
    else ⟨base i 7,1,w,1,v,1⟩

def spec : PCMDecisionTwin.Spec where
  q:=base 5 0
  action:=action
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · simp [base,hv]
    · dsimp
      have hi:(s-1)/8<5:=by unfold base at hs;omega
      have hp:(s-1)%8<8:=by omega
      have hc:(s-1)%8=0 ∨ (s-1)%8=1 ∨ (s-1)%8=2 ∨ (s-1)%8=3 ∨ (s-1)%8=4 ∨ (s-1)%8=5 ∨ (s-1)%8=6 ∨ (s-1)%8=7:=by omega
      rcases hc with h|h|h|h|h|h|h|h <;> simp [h,base,hw,hv] <;> try omega
      all_goals by_cases h1:v=1 <;> by_cases h2:v=2 <;> simp [h1,h2,hw,hv] <;> omega

-- A generic actual phase step with a genuine physical timer scan.
theorem tick (F : ATG.PaperII.Word) (T i p x k l : Nat) (A B : List Nat)
    (hi:i<5) (hp:p<8) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .decision (some (code spec)) F (cfg T (base i p) x k l A B)=
      let r:=action (base i p) (inputSymbol F x) (A.getD k 0) (B.getD l 0)
      cfg T r.dest (moveInput F.length x r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
        (A.set k r.write) (B.set l r.write2) := by
  rw [step_live _ _ _ _ _ _ _ _ _ (by change base i p<base 5 0;unfold base;omega) hw hv]
  rfl

theorem base_decode (i p : Nat) (hp:p<8) :
    base i p≠0 ∧ (base i p-1)/8=i ∧ (base i p-1)%8=p := by unfold base;omega

theorem zeroStep (F : ATG.PaperII.Word) (T i k j L : Nat) (A : List Nat)
    (hi:i<5) (hj:j<L) (hT:L<T) (hA:Good A) :
    iter (step .decision (some (code spec)) F) (cfg T (base i 4) 0 k (j+1) A (tape T L)) 2 =
      cfg T (base i 4) 0 (k+2) (j+2) A (tape T L) := by
  have hv : (tape T L).getD (j+1) 0=1:=by rw [tape_read _ _ _ (by omega)];simp [show j+1≤L by omega]
  have h0:=tick F T i 4 0 k (j+1) A (tape T L) hi (by decide) (read_good _ _ hA) (by rw [hv];decide)
  have h1:=tick F T i 5 0 (k+1) (j+1) A (tape T L) hi (by decide) (read_good _ _ hA) (by rw [hv];decide)
  obtain ⟨h04,h14,h24⟩:=base_decode i 4 (by decide)
  obtain ⟨h05,h15,h25⟩:=base_decode i 5 (by decide)
  rw [hv] at h0 h1
  have ht:(tape T L).set (j+1) 1=tape T L:=(congrArg (fun v=>(tape T L).set (j+1) v) hv.symm).trans (PCMRight.set_same _ _)
  simp [action,h04,h14,h24,moveInput,moveHead,ht] at h0
  simp [action,h05,h15,h25,moveInput,moveHead,ht] at h1
  simp only [iter];rw [h0,h1]

theorem zeroRun (F : ATG.PaperII.Word) (T i k L j : Nat) (A : List Nat)
    (hi:i<5) (hj:j≤L) (hT:L<T) (hA:Good A) :
    iter (step .decision (some (code spec)) F) (cfg T (base i 4) 0 k 1 A (tape T L)) (2*j)=
      cfg T (base i 4) 0 (k+2*j) (j+1) A (tape T L) := by
  induction j with
  | zero=>simp [iter]
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,iter_add,ih (by omega),zeroStep _ _ _ _ _ _ _ hi (by omega) hT hA]
    congr 1

theorem setup (F : ATG.PaperII.Word) (T i b L : Nat) (A : List Nat)
    (hi:i<5) (_hT:L<T) (hA:Good A) :
    iter (step .decision (some (code spec)) F) (cfg T (base i 0) 0 b 1 A (tape T L)) 4=
      cfg T (base i 4) 0 (b+4) 1 (A.set (b+2) 1) (tape T L) := by
  have hv:=read_good (tape T L) 1 (tape_good T L)
  have h0:=tick F T i 0 0 b 1 A (tape T L) hi (by decide) (read_good _ _ hA) hv
  have h1:=tick F T i 1 0 (b+1) 1 A (tape T L) hi (by decide) (read_good _ _ hA) hv
  have h2:=tick F T i 2 0 (b+2) 1 A (tape T L) hi (by decide) (read_good _ _ hA) hv
  have h3:=tick F T i 3 0 (b+3) 1 (A.set (b+2) 1) (tape T L) hi (by decide)
    (read_good _ _ (set_good _ _ _ hA (by decide))) hv
  obtain ⟨a0,b0,c0⟩:=base_decode i 0 (by decide)
  obtain ⟨a1,b1,c1⟩:=base_decode i 1 (by decide)
  obtain ⟨a2,b2,c2⟩:=base_decode i 2 (by decide)
  obtain ⟨a3,b3,c3⟩:=base_decode i 3 (by decide)
  simp [action,a0,b0,c0,moveInput,moveHead] at h0
  simp [action,a1,b1,c1,moveInput,moveHead] at h1
  simp [action,a2,b2,c2,moveInput,moveHead] at h2
  have hs : (A.set (b+2) 1).set (b+3) ((A.set (b+2) 1).getD (b+3) 0)=A.set (b+2) 1 := PCMRight.set_same _ _
  have ht : (A.set (b+2) 1).getD (b+3) 0=A.getD (b+3) 0:=setD_ne _ _ _ _ (by omega)
  rw [ht] at hs
  simp [action,a3,b3,c3,moveInput,moveHead] at h3
  change step .decision (some (code spec)) F (cfg T (base i 3) 0 (b+3) 1 (A.set (b+2) 1) (tape T L))=
    cfg T (base i 4) 0 (b+4) 1 ((A.set (b+2) 1).set (b+3) (A.getD (b+3) 0)) (tape T L) at h3
  rw [hs] at h3
  simp only [iter]; rw [h0,h1,h2,h3]

theorem close (F : ATG.PaperII.Word) (T i k L : Nat) (A : List Nat)
    (hi:i<5) (hT:L<T) (hA:Good A) :
    step .decision (some (code spec)) F (cfg T (base i 4) 0 k (L+1) A (tape T L))=
      cfg T (base i 6) 0 k L (A.set k 2) (tape T L) := by
  have hv : (tape T L).getD (L+1) 0=0:=by rw [tape_read _ _ _ (by omega)];simp
  have h:=tick F T i 4 0 k (L+1) A (tape T L) hi (by decide) (read_good _ _ hA) (by rw [hv];decide)
  rw [hv] at h
  have ht : (tape T L).set (L+1) 0=tape T L:=(congrArg (fun v=>(tape T L).set (L+1) v) hv.symm).trans (PCMRight.set_same _ _)
  obtain ⟨a,b,c⟩:=base_decode i 4 (by decide)
  simpa [action,a,b,c,moveInput,moveHead,ht] using h

theorem rewindTick (F : ATG.PaperII.Word) (T i k L j : Nat) (A : List Nat)
    (hi:i<5) (hT:L<T) (hj:0<j) (hjL:j≤L) (hA:Good A) :
    step .decision (some (code spec)) F (cfg T (base i 6) 0 k j A (tape T L))=
      cfg T (base i 6) 0 k (j-1) A (tape T L) := by
  have hv : (tape T L).getD j 0=1:=by rw [tape_read _ _ _ (by omega)];simp [show j≠0 by omega,hjL]
  have h:=tick F T i 6 0 k j A (tape T L) hi (by decide) (read_good _ _ hA) (by rw [hv];decide)
  rw [hv] at h
  have ht:(tape T L).set j 1=tape T L:=(congrArg (fun v=>(tape T L).set j v) hv.symm).trans (PCMRight.set_same _ _)
  obtain ⟨a,b,c⟩:=base_decode i 6 (by decide)
  simpa [action,a,b,c,moveInput,moveHead,ht] using h

theorem rewindRun (F : ATG.PaperII.Word) (T i k L j : Nat) (A : List Nat)
    (hi:i<5) (hT:L<T) (hj:j≤L) (hA:Good A) :
    iter (step .decision (some (code spec)) F) (cfg T (base i 6) 0 k j A (tape T L)) j=
      cfg T (base i 6) 0 k 0 A (tape T L) := by
  induction j with
  | zero=>rfl
  | succ j ih =>
    rw [iter_shift,rewindTick _ _ _ _ _ _ _ hi hT (by omega) (by omega) hA]
    exact ih (by omega)

theorem next (F : ATG.PaperII.Word) (T i k L : Nat) (A : List Nat)
    (hi:i<5) (hA:Good A) :
    step .decision (some (code spec)) F (cfg T (base i 6) 0 k 0 A (tape T L))=
      cfg T (base (i+1) 0) 0 k 1 A (tape T L) := by
  have hv : (tape T L).getD 0 0=2:=by rw [tape_read _ _ _ (by omega)];simp
  have h:=tick F T i 6 0 k 0 A (tape T L) hi (by decide) (read_good _ _ hA) (by rw [hv];decide)
  rw [hv] at h
  have ht:(tape T L).set 0 2=tape T L:=(congrArg (fun v=>(tape T L).set 0 v) hv.symm).trans (PCMRight.set_same _ _)
  obtain ⟨a,b,c⟩:=base_decode i 6 (by decide)
  simpa [action,a,b,c,moveInput,moveHead,ht] using h

theorem stageRun (F : ATG.PaperII.Word) (T i L : Nat) (hi:i<5) (hT:L<T) :
    iter (step .decision (some (code spec)) F)
      (cfg T (base i 0) 0 (offset 0 L i) 1 (blankPack T L i) (tape T L)) (3*L+6)=
      cfg T (base (i+1) 0) 0 (offset 0 L (i+1)) 1 (blankPack T L (i+1)) (tape T L) := by
  let b:=offset 0 L i
  let A:=blankPack T L i
  let B:=A.set (b+2) 1
  let C:=B.set (b+4+2*L) 2
  let f:=step .decision (some (code spec)) F
  let c:=cfg T (base i 0) 0 b 1 A (tape T L)
  have hA:Good A:=good _ _ _
  have hB:Good B:=set_good _ _ _ hA (by decide)
  have hC:Good C:=set_good _ _ _ hB (by decide)
  have h0:=setup F T i b L A hi hT hA
  have h1:=zeroRun F T i (b+4) L L B hi (by omega) hT hB
  have h2:=close F T i (b+4+2*L) L B hi hT hB
  have h3:=rewindRun F T i (b+4+2*L) L L C hi hT (by omega) hC
  have h4:=next F T i (b+4+2*L) L C hi hC
  have h12:iter f c (4+2*L)=cfg T (base i 4) 0 (b+4+2*L) (L+1) B (tape T L) := by
    rw [iter_add f c 4 (2*L),h0];exact h1
  have h23:iter f c (4+2*L+1)=cfg T (base i 6) 0 (b+4+2*L) L C (tape T L) := by
    rw [iter,h12];exact h2
  have h34:iter f c (4+2*L+1+L)=cfg T (base i 6) 0 (b+4+2*L) 0 C (tape T L) := by
    rw [iter_add f c (4+2*L+1) L,h23];exact h3
  change iter f c _=_
  rw [show 3*L+6=(4+2*L+1+L)+1 by omega,iter,h34]
  change step .decision (some (code spec)) F (cfg T (base i 6) 0 (b+4+2*L) 0 C (tape T L))=_
  rw [h4]
  have hb:b+4+2*L=offset 0 L (i+1):=by dsimp [b];unfold offset;rw [Nat.add_mul,Nat.one_mul];omega
  simp [C,B,A,hb,blankPack,flag,b]

theorem full_init (F : ATG.PaperII.Word) (T L n : Nat) (hn:n≤5) (hT:L<T) :
    iter (step .decision (some (code spec)) F) (cfg T 0 0 0 1 (zeroTape T) (tape T L))
      (1+n*(3*L+6))=
      cfg T (base n 0) 0 (offset 0 L n) 1 (blankPack T L n) (tape T L) := by
  induction n with
  | zero=>
    simp only [Nat.zero_mul,Nat.add_zero,iter]
    rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (by simp [zeroTape]) (read_good _ _ (tape_good _ _))]
    simp [spec,action,base,offset,moveInput,moveHead,blankPack]
  | succ n ih=>
    rw [Nat.succ_mul,←Nat.add_assoc,iter_add,ih (by omega)]
    exact stageRun _ _ _ _ (by omega) hT

theorem five_init (F : ATG.PaperII.Word) (T L : Nat) (hT:offset 0 L 5≤T) :
    iter (step .decision (some (code spec)) F) (cfg T 0 0 0 1 (zeroTape T) (tape T L)) (15*L+31)=
      cfg T spec.q 0 (offset 0 L 5) 1 (blankPack T L 5) (tape T L) ∧
      Packed (blankPack T L 5) 0 L (fun _=>0) (fun _ _=>0) := by
  have hLT:L<T:=by unfold offset at hT;omega
  refine ⟨?_,packed_partial T L 5 hT⟩
  simpa [show 1+5*(3*L+6)=15*L+31 by omega,spec] using full_init F T L 5 (by decide) hLT

#print axioms packed_partial
#print axioms zeroRun
#print axioms stageRun
#print axioms five_init
end ATG.PaperII.PCMInitPacked
