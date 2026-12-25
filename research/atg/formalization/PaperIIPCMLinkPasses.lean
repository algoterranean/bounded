import PaperIIPCMBackSector

/-! Relocatable native macro passes. Their local action contracts are
literal restrictions of a larger native table. Proofs are about the
larger table's actual native steps, not a call to separate machines. -/
namespace ATG.PaperII.PCMLinkPasses
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMFiveSector (Packed offset adjacent scanValue)
open PCMFiveWrites (RowActions heads vals editAll packed_after)
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)

structure ReadPass (P : PCMDecisionCounter.Spec) (o : Nat) : Prop where
  room:o+PCMFiveSector.q≤P.q
  rules:∀ s a z,s<PCMFiveSector.base 5 0→a<4→z<3→
    P.action (o+s) a z=shifted o (PCMFiveSector.action s a z)

theorem reader_at (P : PCMDecisionCounter.Spec) (o : Nat) (R:ReadPass P o)
    (i c : Nat) (hi:i<5) (hc:c<243) :
    ReaderAt P (o+PCMFiveSector.base i c) := by
  refine ⟨by have:=R.room;unfold PCMFiveSector.base PCMFiveSector.q at *;omega,?_⟩
  intro p a w hp ha hw
  rw [show o+PCMFiveSector.base i c+p=o+(PCMFiveSector.base i c+p) by omega,
    R.rules _ _ _ (by unfold PCMFiveSector.base;omega) ha hw]
  have hr := (PCMFiveSector.reader_at i c hi hc).rules p a w hp ha hw
  change PCMFiveSector.action (PCMFiveSector.base i c+p) a w=shifted (PCMFiveSector.base i c) (reader p w) at hr
  rw [hr]
  simp [shifted,Nat.add_assoc]

theorem read_dispatch (P : PCMDecisionCounter.Spec) (o : Nat) (R:ReadPass P o)
    (F : Word) (T i c d x k : Nat) (A : List Nat)
    (hi:i<5) (hc:c<243) (hd:d<3) (hcd:3*c+d<243) (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code P)) F (cfg T (o+PCMFiveSector.base i c+(11+d)) x k A)=
      cfg T (o+PCMFiveSector.base (i+1) (3*c+d)) x k A := by
  have hs:o+PCMFiveSector.base i c+(11+d)<P.q:=by
    have:=R.room;unfold PCMFiveSector.base PCMFiveSector.q at *;omega
  have hw:=read_good A k hA
  rw [step_live _ _ _ _ _ _ _ hs hw,
    show o+PCMFiveSector.base i c+(11+d)=o+(PCMFiveSector.base i c+(11+d)) by omega,
    R.rules _ _ _ (by unfold PCMFiveSector.base;omega) (inputSymbol_bound _ _) hw]
  obtain ⟨h1,h2,h3⟩:=PCMFiveSector.decode i c (11+d) hc (by omega)
  simp [shifted,PCMFiveSector.action,h1,h2,h3,hi,hcd,moveInput,moveHead,Nat.min_eq_right hh,
    show ¬11+d<11 by omega]

theorem readStage (P : PCMDecisionCounter.Spec) (o : Nat) (R:ReadPass P o)
    (F : Word) (T x b L i : Nat) (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (hi:i<5) (hh:x≤F.length+1) :
    iter (step .decision (some (code P)) F)
      (cfg T (o+PCMFiveSector.base i (scanValue H D i)) x (offset b L i) A) (2*L+6)=
      cfg T (o+PCMFiveSector.base (i+1) (scanValue H D (i+1))) x (offset b L (i+1)) A := by
  have hc0:=PCMFiveSector.scan_bound A b L H D pack i (by omega)
  have hc1:=PCMFiveSector.scan_bound A b L H D pack (i+1) (by omega)
  have hc:scanValue H D i<243:=hc0.trans_le (Nat.pow_le_pow_right (by decide : 0<3) (by omega : i≤5))
  have hc':3*scanValue H D i+D i (H i)<243:=by
    rw [←scanValue]
    exact hc1.trans_le (Nat.pow_le_pow_right (by decide : 0<3) (by omega : i+1≤5))
  have hd:=readPos _ _ _ _ _ (pack i hi)
  have hr:=readSector P (o+PCMFiveSector.base i (scanValue H D i)) (reader_at P o R i _ hi hc)
    F T x (offset b L i) L (H i) A (D i) (pack i hi) hh
  have hs:=read_dispatch P o R F T i (scanValue H D i) (D i (H i)) x (stop (offset b L i) L) A hi hc hd hc' hh (pack i hi).good
  rw [show 2*L+6=(2*L+5)+1 by omega,iter,hr,hs,adjacent,scanValue]

theorem readAll (P : PCMDecisionCounter.Spec) (o : Nat) (R:ReadPass P o)
    (F : Word) (T x b L n : Nat) (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (hn:n≤5) (hh:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T o x b A) (n*(2*L+6))=
      cfg T (o+PCMFiveSector.base n (scanValue H D n)) x (offset b L n) A := by
  induction n with
  | zero=>simp [iter,PCMFiveSector.base,scanValue,offset]
  | succ n ih =>
    rw [Nat.succ_mul,iter_add,ih (by omega)]
    exact readStage _ _ R _ _ _ _ _ _ _ _ _ pack (by omega) hh

structure WritePass (P : PCMDecisionCounter.Spec) (o : Nat) (W : RowActions) : Prop where
  room:o+PCMFiveWrites.q<P.q
  rules:∀ s a z,s<PCMFiveWrites.q→a<4→z<3→P.action (o+s) a z=shifted o (PCMFiveWrites.action W s a z)

theorem writer_at (P : PCMDecisionCounter.Spec) (o : Nat) (W : RowActions) (R:WritePass P o W)
    (i : Nat) (hi:i<5) : WriterAt P (o+PCMFiveWrites.base i) (W.w i) (W.dir i) := by
  refine ⟨by have:=R.room;unfold PCMFiveWrites.base PCMFiveWrites.q at *;omega,?_⟩
  intro p a z hp hn ha hz
  rw [show o+PCMFiveWrites.base i+p=o+(PCMFiveWrites.base i+p) by omega,
    R.rules _ _ _ (by unfold PCMFiveWrites.base PCMFiveWrites.q;omega) ha hz]
  have hr := (PCMFiveWrites.writer_at W i hi).rules p a z hp hn ha hz
  change PCMFiveWrites.action W (PCMFiveWrites.base i+p) a z=shifted (PCMFiveWrites.base i) (writer (W.w i) (W.dir i) p z) at hr
  rw [hr]
  simp [shifted,Nat.add_assoc]

theorem write_dispatch (P : PCMDecisionCounter.Spec) (o : Nat) (W : RowActions) (R:WritePass P o W)
    (F : Word) (T i x k : Nat) (A : List Nat) (hi:i<5) (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code P)) F (cfg T (o+PCMFiveWrites.base i+15) x k A)=
      cfg T (o+PCMFiveWrites.base (i+1)) x k A := by
  have hs:o+PCMFiveWrites.base i+15<P.q:=by have:=R.room;unfold PCMFiveWrites.base PCMFiveWrites.q at *;omega
  have hw:=read_good A k hA
  rw [step_live _ _ _ _ _ _ _ hs hw,show o+PCMFiveWrites.base i+15=o+(PCMFiveWrites.base i+15) by omega,
    R.rules _ _ _ (by unfold PCMFiveWrites.base PCMFiveWrites.q;omega) (inputSymbol_bound _ _) hw]
  have h1:(PCMFiveWrites.base i+15)/18=i:=by unfold PCMFiveWrites.base;omega
  have h2:(PCMFiveWrites.base i+15)%18=15:=by unfold PCMFiveWrites.base;omega
  simp [PCMFiveWrites.action,shifted,h1,h2,moveInput,moveHead,Nat.min_eq_right hh]

theorem writeAll (P : PCMDecisionCounter.Spec) (o : Nat) (W : RowActions) (R:WritePass P o W)
    (F : Word) (T x b L n : Nat) (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (moves:∀ i<5,moveHead (H i) (W.dir i)≤L) (hn:n≤5) (hh:x≤F.length+1) :
    ∃ t,t≤n*(2*L+12) ∧
      iter (step .decision (some (code P)) F) (cfg T o x b A) t=
        cfg T (o+PCMFiveWrites.base n) x (offset b L n) (editAll W b L H A n) := by
  induction n with
  | zero=>exact ⟨0,by simp,by simp [iter,PCMFiveWrites.base,offset,editAll]⟩
  | succ n ih =>
    obtain ⟨t,ht,hr⟩:=ih (by omega)
    let B:=editAll W b L H A n
    have pp:=packed_after W A b L H D pack moves n (by omega)
    have H0:Sector B (offset b L n) L (H n) (D n):=by simpa [B,heads,vals] using pp n (by omega)
    obtain ⟨u,hu,hw,HE,hframe⟩:=writeSector P (o+PCMFiveWrites.base n) (W.w n) (W.dir n)
        (writer_at P o W R n (by omega)) F T x (offset b L n) L (H n) B (D n) H0 hh
        (W.legal n (by omega)).1 (W.legal n (by omega)).2 (moves n (by omega))
    refine ⟨t+u+1,by rw [Nat.succ_mul];omega,?_⟩
    rw [iter,iter_add,hr,hw,write_dispatch P o W R F T n x _ _ (by omega) hh HE.good,adjacent]
    rfl

def backAction (s z : Nat) : Action :=
  if s%4=3 then ⟨4*(s/4+1),1,z,1⟩ else shifted (4*(s/4)) (PCMBackSector.backward (s%4) z)

structure BackPass (P : PCMDecisionCounter.Spec) (o : Nat) : Prop where
  room:o+20<P.q
  rules:∀ s a z,s<20→a<4→z<3→P.action (o+s) a z=shifted o (backAction s z)

theorem back_at (P : PCMDecisionCounter.Spec) (o : Nat) (R:BackPass P o)
    (i : Nat) (hi:i<5) : PCMBackSector.BackAt P (o+4*i) := by
  refine ⟨by have:=R.room;omega,?_⟩
  intro p a z hp ha hz
  rw [show o+4*i+p=o+(4*i+p) by omega,R.rules _ _ _ (by omega) ha hz]
  have h1:(4*i+p)%4=p:=by omega
  have h2:(4*i+p)/4=i:=by omega
  simp [backAction,shifted,h1,h2,show p≠3 by omega,Nat.add_assoc]

theorem back_dispatch (P : PCMDecisionCounter.Spec) (o : Nat) (R:BackPass P o)
    (F : Word) (T i x k : Nat) (A : List Nat) (hi:i<5) (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code P)) F (cfg T (o+4*i+3) x k A)=
      cfg T (o+4*(i+1)) x k A := by
  have hs:o+4*i+3<P.q:=by have:=R.room;omega
  have hw:=read_good A k hA
  rw [step_live _ _ _ _ _ _ _ hs hw,show o+4*i+3=o+(4*i+3) by omega,
    R.rules _ _ _ (by omega) (inputSymbol_bound _ _) hw]
  have h1:(4*i+3)%4=3:=by omega
  have h2:(4*i+3)/4=i:=by omega
  simp [backAction,shifted,h1,h2,moveInput,moveHead,Nat.min_eq_right hh]

theorem backAll (P : PCMDecisionCounter.Spec) (o : Nat) (R:BackPass P o)
    (F : Word) (T x b L n : Nat) (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (hn:n≤5) (hh:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T o x (offset b L 5) A) (n*(2*L+6))=
      cfg T (o+4*n) x (offset b L (5-n)) A := by
  induction n with
  | zero=>simp [iter]
  | succ n ih =>
    rw [Nat.succ_mul,iter_add,ih (by omega)]
    let i:=5-(n+1)
    have hi:i<5:=by dsimp [i];omega
    have hr:=PCMBackSector.rewindSector P (o+4*n) (back_at P o R n (by omega))
      F T x (offset b L i) L (H i) A (D i) (pack i hi) hh
    have hs:=back_dispatch P o R F T n x (offset b L i) A (by omega) hh (pack i hi).good
    rw [adjacent,show i+1=5-n by dsimp [i];omega] at hr
    rw [show 2*L+6=(2*L+5)+1 by omega,iter,hr,hs]

#print axioms readAll
#print axioms writeAll
#print axioms backAll
end ATG.PaperII.PCMLinkPasses
