import PaperIIPCMRemaining1052
import PaperINativeSATLiteralRun

/-! Actual second-tape read-only width observer for a one-work decision
source. Matching work heads advance and retreat on every real source move.
An independently supplied one-cell mark on the second work tape is observed
at every genuine source read. The forbidden carry state terminates the
verifier with rejection, never continuing into an assignment search.
The theorem concerns actual native chronology with supplied initialized
tapes, not yet initialization from the pair wire. -/
namespace ATG.PaperII.PCMVerifyMonitor
open PaperI.Native
open PCMClockSplice (Good read_good set_good)
open PCMCutoff (iter iter_add)
open PCMRight (set_same)
abbrev SSpec := PCMDecisionCounter.Spec
abbrev DSpec := PCMDecisionTwin.Spec
abbrev scfg := PCMDecisionCounter.cfg
abbrev dcfg := PCMDecisionTwin.cfg

def q (P : SSpec) := 2*(P.q+2)
def gain (p v : Nat) := if p=1 ∨ v=1 then 1 else 0

def dest (P : SSpec) (bad s p : Nat) : Nat :=
  if s=bad then q P+1 else
  if s=P.q then if p=1 then q P else q P+1 else
  if s=P.q+1 then q P+1 else 2*s+p

def action (P : SSpec) (bad s a w v : Nat) : PCMDecisionTwin.Action :=
  if s/2<P.q ∧ s/2≠bad then
    let r:=P.action (s/2) a w
    ⟨dest P bad r.dest (gain (s%2) v),r.inputMove,r.write,r.workMove,v,r.workMove⟩
  else ⟨q P+1,1,w,1,v,1⟩

theorem gain_bound (p v : Nat) : gain p v<2 := by unfold gain;split <;> decide

theorem gain_idem (p v : Nat) : gain (gain p v) v=gain p v := by
  unfold gain
  split <;> simp_all

theorem gain_iff (p v : Nat) : gain p v=1 ↔ p=1 ∨ v=1 := by
  unfold gain;split <;> simp_all

theorem dest_bound (P : SSpec) (bad s p : Nat) (hs:s≤P.q+1) (hp:p<2) :
    dest P bad s p≤q P+1 := by
  unfold dest q
  split <;> try omega
  split <;> try omega
  · split <;> omega
  · split <;> omega

def spec (P : SSpec) (bad : Nat) : DSpec where
  q:=q P
  action:=action P bad
  pos:=by unfold q;omega
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,h1,h2⟩:=P.legal _ _ _ h.1 ha hw
      exact ⟨dest_bound _ _ _ _ hd (gain_bound _ _),hi,h1,h2,hv,h2⟩
    · simp [hw,hv]

theorem step_exact (P : SSpec) (bad : Nat) (F : Bits) (T s h k p : Nat) (A B : List Nat)
    (hs:s<P.q) (hb:s≠bad) (hp:p<2) (hw:A.getD k 0<3) (hv:B.getD k 0<3) :
    let r:=P.action s (inputSymbol F h) (A.getD k 0)
    step .decision (some (PCMDecisionTwin.code (spec P bad))) F
      (dcfg T (2*s+p) h k k A B)=
      dcfg T (dest P bad r.dest (gain p (B.getD k 0))) (moveInput F.length h r.inputMove)
        (moveHead k r.workMove) (moveHead k r.workMove) (A.set k r.write) B := by
  intro r
  have hq:2*s+p<(spec P bad).q:=by change 2*s+p<q P;unfold q;omega
  have hd:(2*s+p)/2=s:=by omega
  have hm:(2*s+p)%2=p:=by omega
  rw [PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hq hw hv]
  simp only [spec,action,hd,hm,if_pos (And.intro hs hb)]
  rw [set_same]

def sourceRun (P : SSpec) (F : Bits) (c : Config) (n : Nat) : Config :=
  iter (step .decision (some (PCMDecisionCounter.code P)) F) c n

def seen (P : SSpec) (F : Bits) (c : Config) (B : List Nat) (p : Nat) : Nat→Nat
  | 0=>p
  | n+1=>gain (seen P F c B p n) (B.getD ((sourceRun P F c n).workHeads.getD 0 0) 0)

def targetRun (P : SSpec) (bad : Nat) (F : Bits) (c : Config) (n : Nat) : Config :=
  iter (step .decision (some (PCMDecisionTwin.code (spec P bad))) F) c n

theorem seen_bound (P : SSpec) (F : Bits) (c : Config) (B : List Nat) (p n : Nat) (hp:p<2) :
    seen P F c B p n<2 := by cases n with
  | zero=>exact hp
  | succ n=>exact gain_bound _ _

theorem seen_iff (P : SSpec) (F : Bits) (c : Config) (B : List Nat) (p n : Nat) :
    seen P F c B p n=1 ↔ p=1 ∨ ∃ j<n,B.getD ((sourceRun P F c j).workHeads.getD 0 0) 0=1 := by
  induction n with
  | zero=>simp [seen]
  | succ n ih=>
    rw [seen,gain_iff,ih]
    constructor
    · rintro ((hp|⟨j,hj,h⟩)|h)
      · exact Or.inl hp
      · exact Or.inr ⟨j,by omega,h⟩
      · exact Or.inr ⟨n,by omega,h⟩
    · rintro (hp|⟨j,hj,h⟩)
      · exact Or.inl (Or.inl hp)
      · by_cases he:j=n
        · subst j;exact Or.inr h
        · exact Or.inl (Or.inr ⟨j,by omega,h⟩)

/-- Actual simultaneous source/monitor run through the first source exit,
including a carry state if it occurs. No source computation is invented
after that exit. Both physical work tracks have exactly synchronized
heads, and the second is unchanged. -/
theorem mirror (P : SSpec) (bad : Nat) (F : Bits) (T s h k p n : Nat) (A B : List Nat)
    (hs:s<P.q) (hb:s≠bad) (hp:p<2) (gA:Good A) (gB:Good B)
    (live:∀ j<n,let u:=(sourceRun P F (scfg T s h k A) j).state;u<P.q ∧ u≠bad) :
    ∃ v x l C,
      sourceRun P F (scfg T s h k A) n=scfg T v x l C ∧ Good C ∧
      targetRun P bad F (dcfg T (2*s+p) h k k A B) n=
        dcfg T (dest P bad v (seen P F (scfg T s h k A) B p n)) x l l C B := by
  induction n with
  | zero=>
    refine ⟨s,h,k,A,rfl,gA,?_⟩
    have hn:s≠P.q+1:=by omega
    simp [targetRun,iter,seen,dest,hb,show s≠P.q by omega,hn]
  | succ n ih=>
    obtain ⟨v,x,l,C,he,gC,hr⟩:=ih (fun j hj=>live j (by omega))
    have hl:=live n (by omega)
    dsimp only at hl
    rw [he] at hl
    change v<P.q ∧ v≠bad at hl
    let r:=P.action v (inputSymbol F x) (C.getD l 0)
    obtain ⟨hd,hi,hwr,hm⟩:=P.legal v (inputSymbol F x) (C.getD l 0) hl.1 (inputSymbol_bound F x) (read_good C l gC)
    let a:=seen P F (scfg T s h k A) B p n
    have ha:a<2:=seen_bound _ _ _ _ _ _ hp
    have hd0:dest P bad v a=2*v+a:=by
      unfold dest
      rw [if_neg hl.2,if_neg (show v≠P.q by have:=hl.1;omega),if_neg (show v≠P.q+1 by have:=hl.1;omega)]
    refine ⟨r.dest,moveInput F.length x r.inputMove,moveHead l r.workMove,C.set l r.write,?_,set_good _ _ _ gC hwr,?_⟩
    · change step .decision (some (PCMDecisionCounter.code P)) F (sourceRun P F (scfg T s h k A) n)=_
      rw [he,PCMDecisionCounter.step_live _ _ _ _ _ _ _ hl.1 (read_good _ _ gC)]
    · change step .decision (some (PCMDecisionTwin.code (spec P bad))) F
        (targetRun P bad F (dcfg T (2*s+p) h k k A B) n)=_
      rw [hr,hd0,step_exact _ _ _ _ _ _ _ _ _ _ hl.1 hl.2 ha (read_good _ _ gC) (read_good _ _ gB)]
      rw [seen,he]
      rfl

/-- Marker tape has exactly one literal marked cell at the assignment
length (including origin for the empty assignment). The true native
monitor is sensitive only to physically visited positions, not an
unrestricted comparison against the formula width. -/
def markerTape (T a : Nat) : List Nat :=
  (List.range (T+1)).map (fun j=>if j=a then 1 else 0)

theorem marker_read (T a k : Nat) (hk:k≤T) :
    (markerTape T a).getD k 0=if k=a then 1 else 0 := by
  simp [markerTape,List.getD_eq_getElem?_getD,List.getElem?_range (by omega : k<T+1)]

theorem marker_good (T a : Nat) : Good (markerTape T a) := by
  intro w hw
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hw
  split <;> decide

#print axioms step_exact
#print axioms seen_iff
#print axioms mirror
#print axioms marker_read
end ATG.PaperII.PCMVerifyMonitor
