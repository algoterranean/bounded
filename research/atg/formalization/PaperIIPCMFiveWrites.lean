import PaperIIPCMFiveSector

/-! A fixed native finite driver edits all five packed virtual tapes
on one physical work tape according to the supplied fixed native row.
Each write/move respects the actual source left boundary and preserves
the other four sectors. We do not assume a hidden five-tape interpreter. -/
namespace ATG.PaperII.PCMFiveWrites
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMFiveSector (Packed offset adjacent)
open PCMClockSplice (Good read_good set_good)
open PCMCutoff (iter iter_add)

structure RowActions where
  w : Nat→Nat
  dir : Nat→Nat
  legal : ∀ i<5,w i<3 ∧ dir i<3

def q := 90
def base (i : Nat) := 18*i

def action (R : RowActions) (s _a z : Nat) : Action :=
  let i:=s/18
  let p:=s%18
  if p=15 then ⟨base (i+1),1,z,1⟩
  else shifted (base i) (writer (R.w i) (R.dir i) p z)

theorem writer_legal (w dir p z : Nat) (hw:w<3) (hd:dir<3) (hp:p<18) (hz:z<3) :
    (writer w dir p z).dest<18 ∧ (writer w dir p z).inputMove<3 ∧
      (writer w dir p z).write<3 ∧ (writer w dir p z).workMove<3 := by
  have hc:p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17:=by omega
  have hdir:dir=0 ∨ dir=1 ∨ dir=2:=by omega
  have hzz:z=0 ∨ z=1 ∨ z=2:=by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hdir with rfl|rfl|rfl <;> rcases hzz with rfl|rfl|rfl <;> simp [writer,reader,hw]

def spec (R : RowActions) : PCMDecisionCounter.Spec where
  q:=q
  action:=action R
  pos:=by decide
  legal:=by
    intro s a z hs ha hz
    have hi:s/18<5:=by unfold q at hs;omega
    obtain ⟨hw,hd⟩:=R.legal _ hi
    unfold action
    dsimp
    split
    · simp [base,q,hz];omega
    · obtain ⟨h1,h2,h3,h4⟩:=writer_legal (R.w (s/18)) (R.dir (s/18)) (s%18) z hw hd (by omega) hz
      simp [shifted,base,q,h2,h3,h4];omega

theorem writer_at (R : RowActions) (i : Nat) (hi:i<5) :
    WriterAt (spec R) (base i) (R.w i) (R.dir i) := by
  refine ⟨by simp [spec,q,base];omega,?_⟩
  intro p a z hp hnot ha hz
  have h1 : (base i+p)/18=i:=by unfold base;omega
  have h2 : (base i+p)%18=p:=by unfold base;omega
  simp [spec,action,h1,h2,hnot]

theorem dispatch (R : RowActions) (F : Word) (T i x k : Nat) (A : List Nat)
    (hi:i<5) (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code (spec R))) F (cfg T (base i+15) x k A)=
      cfg T (base (i+1)) x k A := by
  have hs:base i+15<(spec R).q:=by simp [spec,q,base];omega
  rw [step_live _ _ _ _ _ _ _ hs (read_good _ _ hA)]
  have h1 : (base i+15)/18=i:=by unfold base;omega
  have h2 : (base i+15)%18=15:=by unfold base;omega
  simp [spec,action,h1,h2,moveInput,moveHead,Nat.min_eq_right hh]

theorem edited_length (A : List Nat) (b h w m : Nat) :
    (edited A b h w m).length=A.length := by unfold edited;split <;> simp;split <;> simp

theorem other_frame (A : List Nat) (b L i j : Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (R : RowActions) (pack:Packed A b L H D) (hi:i<5) (hj:j<5) (hne:i≠j)
    (hm:moveHead (H i) (R.dir i)≤L) :
    Sector (edited A (offset b L i) (H i) (R.w i) (R.dir i))
      (offset b L j) L (H j) (D j) := by
  let B:=edited A (offset b L i) (H i) (R.w i) (R.dir i)
  have Hi:=pack i hi
  have Hj:=pack j hj
  have HE:=edited_sector _ _ _ _ _ _ _ Hi (R.legal i hi).1 (R.legal i hi).2 hm
  have frame : ∀ k, offset b L j≤k → k≤stop (offset b L j) L → B.getD k 0=A.getD k 0 := by
    intro k hk0 hk1
    apply edited_frame _ _ _ _ _ _ _ Hi.head (R.legal i hi).2 hm
    by_cases hlt : j < i
    · left
      have hmul:=Nat.mul_le_mul_right (2*L+4) (show j + 1 ≤ i by omega)
      rw [adjacent] at hk1
      unfold offset at hk1 ⊢
      omega
    · right
      have hmul:=Nat.mul_le_mul_right (2*L+4) (show i + 1 ≤ j by omega)
      rw [adjacent]
      unfold offset at hk0 ⊢
      omega
  refine ⟨Hj.head,by rw [edited_length];exact Hj.room,?_,?_,?_,?_,HE.good⟩
  · rw [frame _ (by omega) (by unfold stop flag;omega),Hj.left]
  · rw [frame _ (by unfold stop flag;omega) (by omega),Hj.right]
  · intro k hk
    rw [frame _ (by unfold flag;omega) (by unfold stop flag;omega),Hj.flags _ hk]
  · intro k hk
    rw [frame _ (by unfold cell;omega) (by unfold stop flag cell;omega),Hj.cells _ hk]

def heads (R : RowActions) (H : Nat→Nat) (n : Nat) : Nat→Nat :=
  fun i=>if i<n then moveHead (H i) (R.dir i) else H i
def vals (R : RowActions) (H : Nat→Nat) (D : Nat→Nat→Nat) (n : Nat) : Nat→Nat→Nat :=
  fun i=>if i<n then update (D i) (H i) (R.w i) else D i

def editAll (R : RowActions) (b L : Nat) (H : Nat→Nat) (A : List Nat) : Nat→List Nat
  | 0=>A
  | n+1=>edited (editAll R b L H A n) (offset b L n) (H n) (R.w n) (R.dir n)

theorem packed_after (R : RowActions) (A : List Nat) (b L : Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (moves:∀ i<5,moveHead (H i) (R.dir i)≤L) (n : Nat) (hn:n≤5) :
    Packed (editAll R b L H A n) b L (heads R H n) (vals R H D n) := by
  induction n with
  | zero=>simpa [editAll,heads,vals] using pack
  | succ n ih =>
    have pp:=ih (by omega)
    intro i hi
    by_cases he:i=n
    · subst i
      have H0:Sector (editAll R b L H A n) (offset b L n) L (H n) (D n):=by
        simpa [heads,vals] using pp n hi
      have HE:=edited_sector _ _ _ _ _ _ _ H0 (R.legal n hi).1 (R.legal n hi).2 (moves n hi)
      simpa [editAll,heads,vals] using HE
    · have hm:moveHead (heads R H n n) (R.dir n)≤L:=by simpa [heads] using moves n (by omega)
      have HE:=other_frame (editAll R b L H A n) b L n i (heads R H n) (vals R H D n)
        R pp (by omega) hi (Ne.symm he) hm
      have hcut : (i<n+1)=(i<n) := propext (by omega)
      simpa [editAll,heads,vals,hcut] using HE

theorem allWrites (R : RowActions) (F : Word) (T x b L n : Nat) (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (moves:∀ i<5,moveHead (H i) (R.dir i)≤L) (hn:n≤5) (hh:x≤F.length+1) :
    ∃ t,t≤n*(2*L+12) ∧
      iter (step .decision (some (code (spec R))) F) (cfg T 0 x b A) t=
        cfg T (base n) x (offset b L n) (editAll R b L H A n) := by
  induction n with
  | zero=>exact ⟨0,by simp,by simp [iter,base,offset,editAll]⟩
  | succ n ih =>
    obtain ⟨t,ht,hr⟩:=ih (by omega)
    let B:=editAll R b L H A n
    have pp:=packed_after R A b L H D pack moves n (by omega)
    have H0:Sector B (offset b L n) L (H n) (D n):=by simpa [B,heads,vals] using pp n (by omega)
    obtain ⟨u,hu,hw,HE,hframe⟩:=writeSector (spec R) (base n) (R.w n) (R.dir n) (writer_at R n (by omega))
        F T x (offset b L n) L (H n) B (D n) H0 hh (R.legal n (by omega)).1 (R.legal n (by omega)).2 (moves n (by omega))
    refine ⟨t+u+1,by rw [Nat.succ_mul];omega,?_⟩
    rw [iter,iter_add,hr,hw,dispatch R F T n x _ _ (by omega) hh HE.good,adjacent]
    rfl

#print axioms other_frame
#print axioms packed_after
#print axioms allWrites
end ATG.PaperII.PCMFiveWrites
