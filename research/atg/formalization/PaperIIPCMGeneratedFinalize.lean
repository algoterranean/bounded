import PaperIIPCMGeneratedTracks

/-! Actual physical finalization of the generated input track.
The old source's accepted marker is the only overwritten data bit.
Boundary and data track heads physically rewind to zero; old source
work tapes and blank future output tape remain unchanged. -/
namespace ATG.PaperII.PCMGeneratedFinalize
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good zeroTape zero_good read_good)
open PCMVirtualInput (data boundary)
open PCMGeneratedTracks (Source spec q fRun gRun lift startBoundary)
open PCMCutoff (iter iter_add iter_shift)

theorem finishLeft (P : Source) (F : Word) (T h k l : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .decision (some (code (spec P))) F
      (cfg (P.q+1) h k l (out.length+2) (out.length+2) 0 A B (data T (mark out)) (startBoundary T) (zeroTape T))=
      cfg (P.q+3) h k l (out.length+1) (out.length+1) 0 A B (data T (mark out)) (startBoundary T) (zeroTape T) := by
  have hq:P.q+1<(spec P).q:=by change P.q+1<q P;unfold q;omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq (read_good _ _ gA) (read_good _ _ gB)
    (read_good _ _ (PCMVirtualInput.data_good _ _)) (read_good _ _ (PCMGeneratedTracks.startBoundary_good _)) (read_good _ _ (zero_good _))]
  simp [spec,PCMGeneratedTracks.action,show ¬P.q+1≤P.q by omega,moveInput,moveHead,hh]

theorem finishWrite (P : Source) (F : Word) (T h k l : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) (ho:out.length+1≤T) :
    step .decision (some (code (spec P))) F
      (cfg (P.q+3) h k l (out.length+1) (out.length+1) 0 A B (data T (mark out)) (startBoundary T) (zeroTape T))=
      cfg (P.q+4) h k l (out.length+1) (out.length+1) 0 A B (data T out) (boundary T out) (zeroTape T) := by
  have hq:P.q+3<(spec P).q:=by change P.q+3<q P;unfold q;omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq (read_good _ _ gA) (read_good _ _ gB)
    (read_good _ _ (PCMVirtualInput.data_good _ _)) (read_good _ _ (PCMGeneratedTracks.startBoundary_good _)) (read_good _ _ (zero_good _))]
  simp [spec,PCMGeneratedTracks.action,show ¬P.q+3≤P.q by omega,moveInput,moveHead,hh,
    PCMGeneratedTracks.data_marker_erase _ _ ho,PCMGeneratedTracks.boundary_finish _ _ ho]

theorem rewindStep (P : Source) (F : Word) (T h k l j : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) (hj:0<j) (hj':j≤out.length+1) :
    step .decision (some (code (spec P))) F
      (cfg (P.q+4) h k l j j 0 A B (data T out) (boundary T out) (zeroTape T))=
      cfg (P.q+4) h k l (j-1) (j-1) 0 A B (data T out) (boundary T out) (zeroTape T) := by
  have hq:P.q+4<(spec P).q:=by change P.q+4<q P;unfold q;omega
  have hb:(boundary T out).getD j 0≠1:=by rw [PCMVirtualInput.boundary_read _ _ _ hj'];simp [show j≠0 by omega];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq (read_good _ _ gA) (read_good _ _ gB)
    (read_good _ _ (PCMVirtualInput.data_good _ _)) (read_good _ _ (PCMVirtualInput.boundary_good _ _)) (read_good _ _ (zero_good _))]
  rw [List.getD_eq_getElem?_getD] at hb
  simp [spec,PCMGeneratedTracks.action,show ¬P.q+4≤P.q by omega,hb,moveInput,moveHead,hh]

theorem rewind (P : Source) (F : Word) (T h k l j : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) (hj:j≤out.length+1) :
    iter (step .decision (some (code (spec P))) F)
      (cfg (P.q+4) h k l j j 0 A B (data T out) (boundary T out) (zeroTape T)) j=
      cfg (P.q+4) h k l 0 0 0 A B (data T out) (boundary T out) (zeroTape T) := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [iter_shift,rewindStep _ _ _ _ _ _ _ _ _ _ hh gA gB (by omega) (by omega)]
    exact ih (by omega)

theorem terminal (P : Source) (F : Word) (T h k l : Nat) (A B : List Nat) (out : Word)
    (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    step .decision (some (code (spec P))) F (cfg (P.q+4) h k l 0 0 0 A B (data T out) (boundary T out) (zeroTape T))=
      cfg (q P) h k l 0 0 0 A B (data T out) (boundary T out) (zeroTape T) := by
  have hq:P.q+4<(spec P).q:=by change P.q+4<q P;unfold q;omega
  have hb:(boundary T out).getD 0 0=1:=rfl
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq (read_good _ _ gA) (read_good _ _ gB)
    (read_good _ _ (PCMVirtualInput.data_good _ _)) (read_good _ _ (PCMVirtualInput.boundary_good _ _)) (read_good _ _ (zero_good _))]
  rw [List.getD_eq_getElem?_getD] at hb
  simp [spec,PCMGeneratedTracks.action,show ¬P.q+4≤P.q by omega,hb,moveInput,moveHead,hh]
  have he:=PCMRight.set_same (boundary T out) 0
  rw [show (boundary T out).getD 0 0=1 by rfl] at he
  rw [he]

theorem generate (P : Source) (F : Word) (T n : Nat) (out : Word)
    (hT:n+1<T) (ht:(fRun P F T n).state=P.q) (hout:(fRun P F T n).output=mark out) :
    ∃ t h k l A B,t≤2*n+5 ∧
      gRun P F T t=cfg (q P) h k l 0 0 0 A B (data T out) (boundary T out) (zeroTape T) ∧
      h≤F.length+1 ∧ Good A ∧ Good B := by
  let E:=fun i=>P.q≤(fRun P F T i).state
  have hE:∃ i,E i:=⟨n,by dsimp [E];rw [ht]⟩
  let j:=Nat.find hE
  have hj:j≤n:=Nat.find_min' hE (by dsimp [E];rw [ht])
  have hJ:E j:=Nat.find_spec hE
  have pre:∀ i<j,(fRun P F T i).state<P.q:=by
    intro i hi
    have hn:=Nat.find_min hE hi;dsimp [E] at hn;omega
  have he:fRun P F T n=fRun P F T j:=by
    unfold fRun PCMNormalizeSearch.baseRun PCMSearchPhase.run
    rw [show n=j+(n-j) by omega,iter_add]
    change iter (step .search (some (PCMSearchTwin.code P)) F) (fRun P F T j) (n-j)=_
    generalize n-j=k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hJ
  obtain ⟨hr,ho⟩:=PCMGeneratedTracks.mirror P F T j (by omega) pre
  obtain ⟨s,h,k,l,A,B,w,hcfg,gA,gB⟩:=PCMSearchPhase.shape P F T 0 0 0 0 (zeroTape T) (zeroTape T) [] j (zero_good _) (zero_good _)
  change fRun P F T j=_ at hcfg
  rw [he,hcfg] at ht hout
  change s=P.q at ht
  change w=mark out at hout
  rw [hcfg] at ho hr
  rw [hout] at ho hr
  change (mark out).length≤j at ho
  simp [mark] at ho
  rw [ht,PCMGeneratedTracks.lift_cfg] at hr
  have hr':gRun P F T (j+1)=cfg (P.q+1) h k l (out.length+2) (out.length+2) 0 A B (data T (mark out)) (startBoundary T) (zeroTape T):=by
    simpa [mark,Nat.add_assoc] using hr
  have inv:∀ i,(fRun P F T i).inputHead≤F.length+1:=by
    intro i
    induction i with
    | zero=>change 0≤F.length+1;omega
    | succ i ih =>
      obtain ⟨v,x,m,p,X,Y,z,hc,gX,gY⟩:=PCMSearchPhase.shape P F T 0 0 0 0 (zeroTape T) (zeroTape T) [] i (zero_good _) (zero_good _)
      change fRun P F T i=_ at hc
      change (step .search (some (PCMSearchTwin.code P)) F (fRun P F T i)).inputHead≤_
      rw [hc]
      by_cases hlive:v<P.q
      · rw [PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hlive (read_good _ _ gX) (read_good _ _ gY)]
        exact moveInput_bound _ _ _
      · rw [terminal_frozen (show (PCMSearchTwin.code P).q≤(PCMSearchTwin.cfg T v x m p X Y z).state by change P.q≤v;omega)]
        rw [hc] at ih
        exact ih
  have hh:=inv j
  rw [hcfg] at hh
  change h≤F.length+1 at hh
  let f:=step .decision (some (code (spec P))) F
  let c0:=cfg 0 0 0 0 0 0 0 (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T)
  have h1:gRun P F T (j+2)=cfg (P.q+3) h k l (out.length+1) (out.length+1) 0 A B (data T (mark out)) (startBoundary T) (zeroTape T):=by
    change f (gRun P F T (j+1))=_
    rw [hr'];exact finishLeft _ _ _ _ _ _ _ _ _ hh gA gB
  have h2:gRun P F T (j+3)=cfg (P.q+4) h k l (out.length+1) (out.length+1) 0 A B (data T out) (boundary T out) (zeroTape T):=by
    change f (gRun P F T (j+2))=_
    rw [h1];exact finishWrite _ _ _ _ _ _ _ _ _ hh gA gB (by omega)
  have h3:gRun P F T (j+3+(out.length+1))=cfg (P.q+4) h k l 0 0 0 A B (data T out) (boundary T out) (zeroTape T):=by
    change iter f c0 _=_
    rw [iter_add]
    change iter f (gRun P F T (j+3)) _=_
    rw [h2];exact rewind _ _ _ _ _ _ _ _ _ _ hh gA gB (by omega)
  refine ⟨j+3+(out.length+1)+1,h,k,l,A,B,by omega,?_,hh,gA,gB⟩
  change f (gRun P F T (j+3+(out.length+1)))=_
  rw [h3];exact terminal _ _ _ _ _ _ _ _ _ hh gA gB

#print axioms finishWrite
#print axioms rewind
#print axioms generate
end ATG.PaperII.PCMGeneratedFinalize
