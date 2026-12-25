import PaperIIPCMVirtualSector

/-! Five actual virtual tape sectors at adjacent boundaries on ONE
physical work tape. A fixed finite controller reads all five head
symbols into base-three state memory. No dynamic index query or
built-in list read is used by the implemented transition table. -/
namespace ATG.PaperII.PCMFiveSector
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMClockSplice (Good)
open PCMCutoff (iter iter_add)

def offset (b L i : Nat) : Nat := b+i*(2*L+4)

theorem adjacent (b L i : Nat) :
    stop (offset b L i) L=offset b L (i+1) := by
  simp [stop,flag,offset,Nat.add_mul]
  omega

def Packed (A : List Nat) (b L : Nat) (H : Nat→Nat) (D : Nat→Nat→Nat) : Prop :=
  ∀ i<5,Sector A (offset b L i) L (H i) (D i)

-- stage i, partial base-three scan c, intra-macro phase p.
def base (i c : Nat) : Nat := 14*(243*i+c)
def q : Nat := 14*(243*6)

def action (s _a w : Nat) : Action :=
  let p:=s%14
  let i:=(s/14)/243
  let c:=(s/14)%243
  if i<5 then
    if p<11 then shifted (base i c) (reader p w)
    else if 3*c+(p-11)<243 then
      ⟨base (i+1) (3*c+(p-11)),1,w,1⟩
    else ⟨q+1,1,w,1⟩
  else ⟨s,1,w,1⟩

theorem reader_legal (p w : Nat) (hp:p<11) (hw:w<3) :
    (reader p w).dest<14 ∧ (reader p w).inputMove<3 ∧
      (reader p w).write<3 ∧ (reader p w).workMove<3 := by
  have hc:p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10:=by omega
  have hz:w=0 ∨ w=1 ∨ w=2:=by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;> decide

def spec : PCMDecisionCounter.Spec where
  q:=q
  action:=action
  pos:=by decide
  legal:=by
    intro s a w hs ha hw
    unfold action
    dsimp
    split
    · rename_i hi
      split
      · rename_i hp
        obtain ⟨hd,hI,hW,hM⟩:=reader_legal _ _ hp hw
        simp [shifted,hI,hW,hM,q,base]
        omega
      · split
        · simp [q,base,hw];omega
        · simp [hw]
    · simp [hw];omega

theorem decode (i c p : Nat) (hc:c<243) (hp:p<14) :
    (base i c+p)%14=p ∧ ((base i c+p)/14)/243=i ∧ ((base i c+p)/14)%243=c := by
  unfold base
  omega

theorem reader_at (i c : Nat) (hi:i<5) (hc:c<243) :
    ReaderAt spec (base i c) := by
  refine ⟨by simp [spec,q,base];omega,?_⟩
  intro p a w hp ha hw
  obtain ⟨h1,h2,h3⟩:=decode i c p hc (by omega)
  simp [spec,action,h1,h2,h3,hi,hp]

theorem dispatch (F : Word) (T i c d x k : Nat) (A : List Nat)
    (hi:i<5) (hc:c<243) (hd:d<3) (hcd:3*c+d<243) (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code spec)) F (cfg T (base i c+(11+d)) x k A)=
      cfg T (base (i+1) (3*c+d)) x k A := by
  have hs : base i c+(11+d)<spec.q := by simp [spec,base,q];omega
  have hw:=PCMClockSplice.read_good A k hA
  rw [step_live _ _ _ _ _ _ _ hs hw]
  obtain ⟨h1,h2,h3⟩:=decode i c (11+d) hc (by omega)
  simp [spec,action,h1,h2,h3,hi,hcd,moveHead,moveInput,Nat.min_eq_right hh,show ¬11+d<11 by omega]

def scanValue (H : Nat→Nat) (D : Nat→Nat→Nat) : Nat→Nat
  | 0=>0
  | i+1=>3*scanValue H D i+D i (H i)

theorem scan_bound (A : List Nat) (b L : Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (i : Nat) (hi:i≤5) :
    scanValue H D i<3^i := by
  induction i with
  | zero=>simp [scanValue]
  | succ i ih =>
    have hs:=ih (by omega)
    have hd:=readPos _ _ _ _ _ (pack i (by omega))
    rw [scanValue,Nat.pow_succ]
    omega

theorem stage (F : Word) (T x b L i : Nat) (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (hi:i<5) (hh:x≤F.length+1) :
    iter (step .decision (some (code spec)) F)
      (cfg T (base i (scanValue H D i)) x (offset b L i) A) (2*L+6)=
      cfg T (base (i+1) (scanValue H D (i+1))) x (offset b L (i+1)) A := by
  have hc0:=scan_bound A b L H D pack i (by omega)
  have hc1:=scan_bound A b L H D pack (i+1) (by omega)
  have hc:scanValue H D i<243 := hc0.trans_le (Nat.pow_le_pow_right (by decide : 0<3) (by omega : i≤5))
  have hc':3*scanValue H D i+D i (H i)<243 := by
    rw [←scanValue]
    exact hc1.trans_le (Nat.pow_le_pow_right (by decide : 0<3) (by omega : i+1≤5))
  have hd:=readPos _ _ _ _ _ (pack i hi)
  have hr:=readSector spec (base i (scanValue H D i)) (reader_at i _ hi hc)
      F T x (offset b L i) L (H i) A (D i) (pack i hi) hh
  have hs:=dispatch F T i (scanValue H D i) (D i (H i)) x (stop (offset b L i) L) A hi hc hd hc' hh (pack i hi).good
  rw [show 2*L+6=(2*L+5)+1 by omega,iter,hr,hs,adjacent,scanValue]

theorem allReads (F : Word) (T x b L n : Nat) (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (hn:n≤5) (hh:x≤F.length+1) :
    iter (step .decision (some (code spec)) F) (cfg T 0 x b A) (n*(2*L+6))=
      cfg T (base n (scanValue H D n)) x (offset b L n) A := by
  induction n with
  | zero=>simp [iter,base,scanValue,offset]
  | succ n ih =>
    rw [Nat.succ_mul,iter_add,ih (by omega)]
    exact stage _ _ _ _ _ _ _ _ _ pack (by omega) hh

theorem fiveReads (F : Word) (T x b L : Nat) (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (hh:x≤F.length+1) :
    iter (step .decision (some (code spec)) F) (cfg T 0 x b A) (10*L+30)=
      cfg T (base 5 (scanValue H D 5)) x (offset b L 5) A := by
  simpa [show 5*(2*L+6)=10*L+30 by omega] using allReads F T x b L 5 A H D pack (by decide) hh

#print axioms reader_at
#print axioms allReads
#print axioms fiveReads
end ATG.PaperII.PCMFiveSector
