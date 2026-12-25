import PaperIIGeneratedList

/-! Actual native dynamic three-outcome certificate stage compilation.
The two verification routines are real native decision codes. Their
successful stopping states choose YES (positive) or NO (negative); if
both fail, physical cleanup branches into the single shared list tail.
No SAT-correctness assertion is built into these verifier routines. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.DynamicStages
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove ATG.PaperII.FiniteList ATG.PaperII.GeneratedList

abbrev Bits := PaperI.Native.Bits

theorem shift_twice (a b : Nat) (c : Config) :
    shiftConfig a (shiftConfig b c)=shiftConfig (a+b) c := by
  cases c; simp [shiftConfig,Nat.add_assoc]

theorem inv_shift (A B : Code) (F : Bits) (T i yes no : Nat) (c : Config)
    (h : PaperI.Native.Inv .decision (some B) F T i c) :
    PaperI.Native.Inv .decision (some (branchCode A B yes no)) F T i (shiftConfig A.q c) := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
  change A.q+c.state≤A.q+B.q+1
  change c.state≤B.q+1 at h0
  omega

theorem origin_entry_inv (D : Code) (F : Bits) (T i entry : Nat) (h : entry≤D.q+1) :
    PaperI.Native.Inv .decision (some D) F T i {initial .decision (some D) T with state:=entry} :=
  inv_replace_state D D F T i entry _ (inv_mono (PaperI.Native.initial_inv .decision (some D) F T) (Nat.zero_le _)) h

/-- Two genuine mover passes clear BOTH occupied data tapes. Use the same
physical contract as the native key movement theorem: contiguous trit
words, heads/sentinel at origins, all auxiliary tapes blank. -/
def cleanupThenAt (D : Code) (entry : Nat) : Code :=
  branchCode moveCode (branchCode moveCode D entry entry) 0 0

def cleanupTime (key old : Bits) : Nat := move_time key old+move_time [] key

theorem cleanupThenAt_legal (D : Code) (entry : Nat) (hd : Legal .decision D)
    (he : entry≤D.q+1) : Legal .decision (cleanupThenAt D entry) := by
  have hinner:=branch_legal_wide moveCode D entry entry moveCode_legal hd he he
  exact branch_legal_wide _ _ _ _ moveCode_legal hinner (Nat.zero_le _) (Nat.zero_le _)

theorem cleanupThenAt_q (D : Code) (entry : Nat) : (cleanupThenAt D entry).q=6+D.q := by simp [cleanupThenAt,branchCode,moveCode]; omega

theorem move_run (key old F : Bits) (T : Nat) (h : K key old≤T) :
    Runs moveCode F (initialCfg key old T) (move_time key old) (finalCfg key T) :=
  ⟨move_last key old F T h,fun j hj=>move_live key old F T j h hj⟩

theorem moved_to_erase (key : Bits) (T : Nat) (hk : key.length≤T) :
    {finalCfg key T with state:=0}=initialCfg [] key T := by
  simp [finalCfg,initialCfg,KeyMove.cfg,symbol_tab T key hk,symbol_tab T [] (Nat.zero_le _),blank_tab,tape]

/-- The actually moved data are erased by a second native mover pass,
then control enters any specified legal native continuation entry. -/
theorem cleanupThenAt_run (D : Code) (entry : Nat) (key old F : Bits)
    (T i u : Nat) (z : Config) (hd : Legal .decision D) (he : entry≤D.q+1)
    (hT : K key old≤T)
    (hD : Runs D F {initial .decision (some D) T with state:=entry} u z) :
    Runs (cleanupThenAt D entry) F (initialCfg key old T)
      (cleanupTime key old+u) (shiftConfig 6 z) := by
  let E:=branchCode moveCode D entry entry
  have hE : Legal .decision E := branch_legal_wide _ _ _ _ moveCode_legal hd he he
  have hk : key.length≤T := Nat.le_trans (Nat.le_max_left _ _) hT
  have hiD : PaperI.Native.Inv .decision (some D) F T
      (i+move_time key old+move_time [] key) {finalCfg [] T with state:=entry} := by
    have hEq : {finalCfg [] T with state:=entry}={initial .decision (some D) T with state:=entry} := by
      have hz:=erase_end D T hd
      rw [←hz]
    rw [hEq]
    exact origin_entry_inv D F T _ entry he
  have hde : Runs D F {finalCfg [] T with state:=entry} u z := by
    have hEq : {finalCfg [] T with state:=entry}={initial .decision (some D) T with state:=entry} := by
      have hz:=erase_end D T hd
      rw [←hz]
    rw [hEq]
    exact hD
  have hiE0 : PaperI.Native.Inv .decision (some moveCode) F T (i+move_time key old) (initialCfg [] key T) :=
    inv_mono (KeyMove.initial_inv [] key F T) (Nat.zero_le _)
  have hErun := run_branch_then moveCode D F (initialCfg [] key T) (finalCfg [] T) z T
    (i+move_time key old) (move_time [] key) u entry entry entry
    moveCode_legal hd hiE0 (by unfold move_time; omega)
    (erase_run key F T hk) (Or.inl ⟨rfl,rfl⟩) hde hiD
  have hi : PaperI.Native.Inv .decision (some moveCode) F T i (initialCfg key old T) :=
    inv_mono (KeyMove.initial_inv key old F T) (Nat.zero_le _)
  have hiE : PaperI.Native.Inv .decision (some E) F T (i+move_time key old)
      {finalCfg key T with state:=0} := by
    rw [moved_to_erase key T hk]
    exact inv_replace_state moveCode E F T _ 0 (initialCfg [] key T) hiE0 (Nat.zero_le _)
  have hnext : Runs E F {finalCfg key T with state:=0}
      (move_time [] key+u) (shiftConfig moveCode.q z) := by
    rw [moved_to_erase key T hk]
    exact hErun
  have htotal:=run_branch_then moveCode E F (initialCfg key old T) (finalCfg key T)
    (shiftConfig moveCode.q z) T i (move_time key old) (move_time [] key+u) 0 0 0
    moveCode_legal hE hi (by unfold move_time; omega) (move_run key old F T hT)
    (Or.inl ⟨rfl,rfl⟩) hnext hiE
  simpa [cleanupThenAt,cleanupTime,Nat.add_assoc,shift_twice,moveCode] using htotal

/-- Actual skip from the blank-origin entry of D inside reset/erase/D.
No copy of D is made when a second branch targets this internal offset. -/
theorem cleanThen_skip (D : Code) (F : Bits) (T i u : Nat) (z : Config)
    (hd : Legal .decision D) (hD : Runs D F (initial .decision (some D) T) u z) :
    Runs (cleanThen D) F {initial .decision (some (cleanThen D)) T with state:=4}
      u (shiftConfig 4 z) := by
  have hiD := inv_mono (PaperI.Native.initial_inv .decision (some D) F T) (show 0≤i from Nat.zero_le _)
  have hE := run_branch_suffix moveCode D F _ z T i u 0 0 moveCode_legal hd hiD hD
  have hiE := inv_shift moveCode D F T i 0 0 _ hiD
  have hR := run_branch_suffix resetCode (eraseThen D) F _ _ T i u 0 0
      resetCode_legal (eraseThen_legal D hd) hiE hE
  have hentry : shiftConfig resetCode.q (shiftConfig moveCode.q (initial .decision (some D) T)) =
      {initial .decision (some (cleanThen D)) T with state:=4} := by
    rw [shift_twice,same_origin D (cleanThen D) T hd (cleanThen_legal D hd)]
    rfl
  rw [hentry,shift_twice] at hR
  exact hR

#print axioms shift_twice
#print axioms inv_shift
#print axioms origin_entry_inv
#print axioms cleanupThenAt_legal
#print axioms cleanupThenAt_q
#print axioms move_run
#print axioms moved_to_erase
#print axioms cleanupThenAt_run
#print axioms cleanThen_skip
end ATG.PaperII.DynamicStages

namespace ATG.PaperII.DynamicStages
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove ATG.PaperII.FiniteList ATG.PaperII.GeneratedList

theorem skip_cleanup (D : Code) (entry : Nat) (F : Bits) (T i u : Nat) (c z : Config)
    (hd : Legal .decision D) (he : entry≤D.q+1)
    (hi : PaperI.Native.Inv .decision (some D) F T i c) (h : Runs D F c u z) :
    Runs (cleanupThenAt D entry) F (shiftConfig 6 c) u (shiftConfig 6 z) ∧
    PaperI.Native.Inv .decision (some (cleanupThenAt D entry)) F T i (shiftConfig 6 c) := by
  let B:=branchCode moveCode D entry entry
  have hB:=branch_legal_wide moveCode D entry entry moveCode_legal hd he he
  have hb:=run_branch_suffix moveCode D F c z T i u entry entry moveCode_legal hd hi h
  have hib:=inv_shift moveCode D F T i entry entry c hi
  have ht:=run_branch_suffix moveCode B F _ _ T i u 0 0 moveCode_legal hB hib hb
  have hit:=inv_shift moveCode B F T i 0 0 _ hib
  simpa [cleanupThenAt,shift_twice,moveCode] using And.intro ht hit

theorem skip_clean (D : Code) (F : Bits) (T i u : Nat) (c z : Config)
    (hd : Legal .decision D)
    (hi : PaperI.Native.Inv .decision (some D) F T i c) (h : Runs D F c u z) :
    Runs (cleanThen D) F (shiftConfig 4 c) u (shiftConfig 4 z) ∧
    PaperI.Native.Inv .decision (some (cleanThen D)) F T i (shiftConfig 4 c) := by
  let B:=eraseThen D
  have hb:=run_branch_suffix moveCode D F c z T i u 0 0 moveCode_legal hd hi h
  have hib:=inv_shift moveCode D F T i 0 0 c hi
  have ht:=run_branch_suffix resetCode B F _ _ T i u 0 0 resetCode_legal (eraseThen_legal D hd) hib hb
  have hit:=inv_shift resetCode B F T i 0 0 _ hib
  simpa [cleanThen,eraseThen,shift_twice,resetCode,moveCode] using And.intro ht hit

/-- A real checker report carries its actual native terminal row. When it
fails, its physical data layout may contain two arbitrary contiguous words
to be cleaned by the verified two-mover routine. -/
structure CheckReport where
  ticks : Nat
  last : Config
  key : Bits
  old : Bits

def checkReady (C : Code) (F : Bits) (T : Nat) (r : CheckReport) : Prop :=
  0<r.ticks ∧ Runs C F (initial .decision (some C) T) r.ticks r.last ∧
  (r.last.state=C.q ∨
    (r.last.state=C.q+1 ∧ K r.key r.old≤T ∧
      r.last=shiftConfig (C.q+1) (initialCfg r.key r.old T)))

def checkOK (C : Code) (r : CheckReport) : Prop := r.last.state=C.q
instance (C : Code) (r : CheckReport) : Decidable (checkOK C r) := inferInstanceAs (Decidable (_=_))

theorem check_failed_layout (C : Code) (F : Bits) (T : Nat) (r : CheckReport)
    (h : checkReady C F T r) (hn : ¬checkOK C r) :
    r.last.state=C.q+1 ∧ K r.key r.old≤T ∧
      {r.last with state:=0}=initialCfg r.key r.old T := by
  rcases h.2.2 with hs|⟨hs,hT,he⟩
  · exact False.elim (hn hs)
  · exact ⟨hs,hT,by rw [he]; rfl⟩

/-- One shared tail D. All paths use genuine native table branch targets;
D is emitted only once, even though either generated-key mismatch or both
checkers failing can continue into that same D. -/
def missTail (D : Code) : Code := cleanThen D
def rFailure (D : Code) : Code := cleanupThenAt (missTail D) 4
def rBlock (R D : Code) : Code :=
  branchCode R (rFailure D) ((rFailure D).q+1) 0
def pFailure (R D : Code) : Code := cleanupThenAt (rBlock R D) 0
def pBlock (P R D : Code) : Code :=
  branchCode P (pFailure R D) (pFailure R D).q 0
def matchBlock (P R D : Code) : Code := cleanThen (pBlock P R D)
def missOffset (P R : Code) := 4+P.q+6+R.q+6
def dynamicStage (G P R D : Code) : Code :=
  branchCode (generatedComposite G) (matchBlock P R D) 0 (missOffset P R)

theorem missTail_q (D : Code) : (missTail D).q=4+D.q := by
  simp [missTail,cleanThen,eraseThen,branchCode,resetCode,moveCode]; omega
theorem rFailure_q (D : Code) : (rFailure D).q=10+D.q := by
  rw [rFailure,cleanupThenAt_q,missTail_q]; omega
theorem rBlock_q (R D : Code) : (rBlock R D).q=R.q+10+D.q := by
  simp [rBlock,branchCode,rFailure_q,Nat.add_assoc]
theorem pFailure_q (R D : Code) : (pFailure R D).q=6+R.q+10+D.q := by
  rw [pFailure,cleanupThenAt_q,rBlock_q]; omega
theorem pBlock_q (P R D : Code) : (pBlock P R D).q=P.q+6+R.q+10+D.q := by
  simp [pBlock,branchCode,pFailure_q,Nat.add_assoc]
theorem matchBlock_q (P R D : Code) : (matchBlock P R D).q=missOffset P R+(missTail D).q := by
  simp [matchBlock,cleanThen,eraseThen,branchCode,pBlock_q,missTail_q,missOffset,
    resetCode,moveCode,Nat.add_assoc]; omega
theorem dynamicStage_q (G P R D : Code) : (dynamicStage G P R D).q=G.q+P.q+R.q+25+D.q := by
  simp [dynamicStage,generatedComposite,branchCode,moveCompareCode,moveCode,code,matchBlock_q,
    missOffset,missTail_q,Nat.add_assoc]; omega

theorem rFailure_legal (D : Code) (hd : Legal .decision D) : Legal .decision (rFailure D) :=
  cleanupThenAt_legal _ _ (cleanThen_legal D hd) (by rw [missTail_q]; omega)
theorem rBlock_legal (R D : Code) (hr : Legal .decision R) (hd : Legal .decision D) :
    Legal .decision (rBlock R D) :=
  branch_legal_wide _ _ _ _ hr (rFailure_legal D hd) (Nat.le_refl _) (Nat.zero_le _)
theorem pFailure_legal (R D : Code) (hr : Legal .decision R) (hd : Legal .decision D) :
    Legal .decision (pFailure R D) :=
  cleanupThenAt_legal _ _ (rBlock_legal R D hr hd) (Nat.zero_le _)
theorem pBlock_legal (P R D : Code) (hp : Legal .decision P) (hr : Legal .decision R)
    (hd : Legal .decision D) : Legal .decision (pBlock P R D) :=
  branch_legal_wide _ _ _ _ hp (pFailure_legal R D hr hd) (by omega) (Nat.zero_le _)
theorem matchBlock_legal (P R D : Code) (hp : Legal .decision P) (hr : Legal .decision R)
    (hd : Legal .decision D) : Legal .decision (matchBlock P R D) :=
  cleanThen_legal _ (pBlock_legal P R D hp hr hd)
theorem dynamicStage_legal (G P R D : Code) (hg : Legal .decision G) (hp : Legal .decision P)
    (hr : Legal .decision R) (hd : Legal .decision D) : Legal .decision (dynamicStage G P R D) :=
  branch_legal_wide _ _ _ _ (generatedComposite_legal _ hg) (matchBlock_legal P R D hp hr hd)
    (Nat.zero_le _) (by rw [matchBlock_q]; omega)

#print axioms skip_cleanup
#print axioms skip_clean
#print axioms check_failed_layout
#print axioms missTail_q
#print axioms rFailure_q
#print axioms rBlock_q
#print axioms pFailure_q
#print axioms pBlock_q
#print axioms matchBlock_q
#print axioms dynamicStage_q
#print axioms rFailure_legal
#print axioms rBlock_legal
#print axioms pFailure_legal
#print axioms pBlock_legal
#print axioms matchBlock_legal
#print axioms dynamicStage_legal
end ATG.PaperII.DynamicStages

namespace ATG.PaperII.DynamicStages
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove ATG.PaperII.FiniteList ATG.PaperII.GeneratedList

/-- The common miss tail is a real nested suffix. This proof shows that
jumping directly to its one physical entry does not duplicate the tail. -/
theorem miss_suffix_run (P R D : Code) (F : Bits) (T i u : Nat) (c z : Config)
    (hp : Legal .decision P) (hr : Legal .decision R) (hd : Legal .decision D)
    (hi : PaperI.Native.Inv .decision (some (missTail D)) F T i c)
    (h : Runs (missTail D) F c u z) :
    Runs (matchBlock P R D) F (shiftConfig (missOffset P R) c) u
      (shiftConfig (missOffset P R) z) := by
  have hM : Legal .decision (missTail D) := cleanThen_legal D hd
  obtain ⟨h1,i1⟩:=skip_cleanup (missTail D) 4 F T i u c z hM (by rw [missTail_q]; omega) hi h
  have h2:=run_branch_suffix R (rFailure D) F _ _ T i u ((rFailure D).q+1) 0 hr
    (rFailure_legal D hd) i1 h1
  have i2:=inv_shift R (rFailure D) F T i ((rFailure D).q+1) 0 _ i1
  obtain ⟨h3,i3⟩:=skip_cleanup (rBlock R D) 0 F T i u _ _ (rBlock_legal R D hr hd)
    (Nat.zero_le _) i2 h2
  have h4:=run_branch_suffix P (pFailure R D) F _ _ T i u (pFailure R D).q 0 hp
    (pFailure_legal R D hr hd) i3 h3
  have i4:=inv_shift P (pFailure R D) F T i (pFailure R D).q 0 _ i3
  obtain ⟨h5,_⟩:=skip_clean (pBlock P R D) F T i u _ _ (pBlock_legal P R D hp hr hd) i4 h4
  simpa [matchBlock,missOffset,shift_twice,Nat.add_assoc] using h5

def Rtime (R : Code) (r : CheckReport) (tail : Nat) : Nat :=
  if checkOK R r then r.ticks else r.ticks+(cleanupTime r.key r.old+tail)
def Ranswer (R : Code) (r : CheckReport) (tail : Bool) : Bool :=
  if checkOK R r then false else tail
def Ptime (P R : Code) (p r : CheckReport) (tail : Nat) : Nat :=
  if checkOK P p then p.ticks else p.ticks+(cleanupTime p.key p.old+Rtime R r tail)
def Panswer (P R : Code) (p r : CheckReport) (tail : Bool) : Bool :=
  if checkOK P p then true else Ranswer R r tail

/-- Actual negative-checker stage: its genuine YES means overall NO.
Its genuine NO is not treated as a SAT verdict: it invokes the two
mover cleanup paths, then the shared tail's actual computation. -/
theorem rBlock_run (R D : Code) (F : Bits) (T u : Nat) (r : CheckReport) (b : Bool)
    (hr : Legal .decision R) (hd : Legal .decision D) (rr : checkReady R F T r)
    (hTail : ¬checkOK R r → ∃ z, Runs D F (initial .decision (some D) T) u z ∧
      z.state=(if b then D.q else D.q+1)) :
    ∃ z, Runs (rBlock R D) F (initial .decision (some (rBlock R D)) T) (Rtime R r u) z ∧
      z.state=(if Ranswer R r b then (rBlock R D).q else (rBlock R D).q+1) := by
  let A:=rBlock R D
  let B:=rFailure D
  let c:=initial .decision (some R) T
  have hA:=rBlock_legal R D hr hd
  have hB:=rFailure_legal D hd
  have hinit : initial .decision (some A) T=c := same_origin A R T hA hr
  have hi:=PaperI.Native.initial_inv .decision (some R) F T
  by_cases hOK:checkOK R r
  · have hh:=run_exit R B F c r.last T 0 r.ticks (B.q+1) 0 hr hi rr.1 rr.2.1
    refine ⟨branchCfg R.q (R.q+(B.q+1)) (R.q+0) r.last,?_,?_⟩
    · change Runs A F (initial .decision (some A) T) (Rtime R r u) _
      rw [hinit,Rtime,if_pos hOK]
      exact hh
    · have hstate : r.last.state=R.q := hOK
      simp [Ranswer,hOK,branchCfg,branchDest,hstate,rBlock,branchCode,B,Nat.add_assoc]
  · obtain ⟨z,hD,hz⟩:=hTail hOK
    have ⟨hstate,hT,hdata⟩:=check_failed_layout R F T r rr hOK
    have hSkip:=cleanThen_skip D F T 0 u z hd hD
    have hClean:=cleanupThenAt_run (missTail D) 4 r.key r.old F T r.ticks u (shiftConfig 4 z)
      (cleanThen_legal D hd) (by rw [missTail_q]; omega) hT hSkip
    have hNext : Runs B F {r.last with state:=0} (cleanupTime r.key r.old+u)
        (shiftConfig 6 (shiftConfig 4 z)) := by
      rw [hdata]
      exact hClean
    have hiB : PaperI.Native.Inv .decision (some B) F T (0+r.ticks) {r.last with state:=0} :=
      inv_replace_state R B F T _ 0 _ (run_inv R F c r.last T 0 r.ticks hr hi rr.2.1) (Nat.zero_le _)
    have hrun := run_branch_then R B F c r.last _ T 0 r.ticks _ (B.q+1) 0 0 hr hB hi rr.1 rr.2.1
      (Or.inr ⟨hstate,rfl⟩) hNext hiB
    refine ⟨shiftConfig R.q (shiftConfig 6 (shiftConfig 4 z)),?_,?_⟩
    · change Runs A F (initial .decision (some A) T) (Rtime R r u) _
      rw [hinit,Rtime,if_neg hOK]
      exact hrun
    · rw [Ranswer,if_neg hOK]
      change R.q+(6+(4+z.state))=(if b then A.q else A.q+1)
      have hq:=rBlock_q R D
      rw [hz,hq]
      cases b <;> simp <;> omega

/-- Positive native checker is evaluated first. Failure invokes actual
cleanup and the actual negative checker; neither failure is a verdict. -/
theorem pBlock_run (P R D : Code) (F : Bits) (T u : Nat) (p r : CheckReport) (b : Bool)
    (hp : Legal .decision P) (hr : Legal .decision R) (hd : Legal .decision D)
    (pr : checkReady P F T p) (rr : ¬checkOK P p→checkReady R F T r)
    (hTail : ¬checkOK P p → ¬checkOK R r → ∃ z, Runs D F (initial .decision (some D) T) u z ∧
      z.state=(if b then D.q else D.q+1)) :
    ∃ z, Runs (pBlock P R D) F (initial .decision (some (pBlock P R D)) T) (Ptime P R p r u) z ∧
      z.state=(if Panswer P R p r b then (pBlock P R D).q else (pBlock P R D).q+1) := by
  let A:=pBlock P R D
  let B:=pFailure R D
  let c:=initial .decision (some P) T
  have hA:=pBlock_legal P R D hp hr hd
  have hB:=pFailure_legal R D hr hd
  have hinit : initial .decision (some A) T=c:=same_origin A P T hA hp
  have hi:=PaperI.Native.initial_inv .decision (some P) F T
  by_cases hOK:checkOK P p
  · have hh:=run_exit P B F c p.last T 0 p.ticks B.q 0 hp hi pr.1 pr.2.1
    refine ⟨branchCfg P.q (P.q+B.q) (P.q+0) p.last,?_,?_⟩
    · change Runs A F (initial .decision (some A) T) (Ptime P R p r u) _
      rw [hinit,Ptime,if_pos hOK]
      exact hh
    · have hstate : p.last.state=P.q:=hOK
      simp [Panswer,hOK,branchCfg,branchDest,hstate,pBlock,branchCode,B]
  · obtain ⟨z,hR,hz⟩:=rBlock_run R D F T u r b hr hd (rr hOK) (hTail hOK)
    have ⟨hstate,hT,hdata⟩:=check_failed_layout P F T p pr hOK
    have hR' : Runs (rBlock R D) F {initial .decision (some (rBlock R D)) T with state:=0}
      (Rtime R r u) z := by
      have hzero : {initial .decision (some (rBlock R D)) T with state:=0}=
          initial .decision (some (rBlock R D)) T := by
        rw [origin_as_cfg _ T (rBlock_legal R D hr hd)]
        rfl
      rw [hzero]
      exact hR
    have hClean:=cleanupThenAt_run (rBlock R D) 0 p.key p.old F T p.ticks (Rtime R r u) z
      (rBlock_legal R D hr hd) (Nat.zero_le _) hT hR'
    have hNext : Runs B F {p.last with state:=0} (cleanupTime p.key p.old+Rtime R r u)
        (shiftConfig 6 z) := by rw [hdata]; exact hClean
    have hiB : PaperI.Native.Inv .decision (some B) F T (0+p.ticks) {p.last with state:=0} :=
      inv_replace_state P B F T _ 0 _ (run_inv P F c p.last T 0 p.ticks hp hi pr.2.1) (Nat.zero_le _)
    have hrun:=run_branch_then P B F c p.last _ T 0 p.ticks _ B.q 0 0 hp hB hi pr.1 pr.2.1
      (Or.inr ⟨hstate,rfl⟩) hNext hiB
    refine ⟨shiftConfig P.q (shiftConfig 6 z),?_,?_⟩
    · change Runs A F (initial .decision (some A) T) (Ptime P R p r u) _
      rw [hinit,Ptime,if_neg hOK]
      exact hrun
    · rw [Panswer,if_neg hOK]
      change P.q+(6+z.state)=(if Ranswer R r b then A.q else A.q+1)
      rw [hz,pBlock_q,rBlock_q]
      split <;> omega

#print axioms miss_suffix_run
#print axioms rBlock_run
#print axioms pBlock_run
end ATG.PaperII.DynamicStages

namespace ATG.PaperII.DynamicStages
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove ATG.PaperII.FiniteList ATG.PaperII.GeneratedList

def continues (P R : Code) (g : Report) (p r : CheckReport) (F : Bits) : Prop :=
  g.key≠F ∨ (g.key=F ∧ ¬checkOK P p ∧ ¬checkOK R r)
def matchCleanup (g : Report) (F : Bits) :=
  common g.key F+2+move_time [] g.key
def stageTime (P R : Code) (g : Report) (p r : CheckReport) (F : Bits) (tail : Nat) :=
  generatedTime g F+(matchCleanup g F+(if g.key=F then Ptime P R p r tail else tail))
def stageAnswer (P R : Code) (g : Report) (p r : CheckReport) (F : Bits) (tail : Bool) :=
  if g.key=F then Panswer P R p r tail else tail

/-- The whole actual native stage implements dynamic key match followed
by actual positive and negative verifier calls. YES/NO are returned
only from the corresponding real checker YES; both failures and key
misses proceed into the SAME physical compiled tail. -/
theorem dynamicStage_run (G P R D : Code) (F : Bits) (T u : Nat)
    (g : Report) (p r : CheckReport) (b : Bool)
    (hg : Legal .decision G) (hp : Legal .decision P) (hr : Legal .decision R) (hd : Legal .decision D)
    (gr : ready G F T g)
    (pr : g.key=F → checkReady P F T p)
    (rr : g.key=F → ¬checkOK P p → checkReady R F T r)
    (hTail : continues P R g p r F → ∃ z, Runs D F (initial .decision (some D) T) u z ∧
      z.state=(if b then D.q else D.q+1)) :
    ∃ z, Runs (dynamicStage G P R D) F (initial .decision (some (dynamicStage G P R D)) T)
      (stageTime P R g p r F u) z ∧
      z.state=(if stageAnswer P R g p r F b then (dynamicStage G P R D).q else (dynamicStage G P R D).q+1) := by
  let A:=generatedComposite G
  let B:=matchBlock P R D
  let C:=dynamicStage G P R D
  let c:=initial .decision (some A) T
  let t:=generatedTime g F
  let j:=common g.key F
  let mid:=Comparator.cfg g.key T (if g.key=F then A.q else A.q+1) j (j+1)
  have hA : Legal .decision A:=generatedComposite_legal G hg
  have hB : Legal .decision B:=matchBlock_legal P R D hp hr hd
  have hC : Legal .decision C:=dynamicStage_legal G P R D hg hp hr hd
  have hinit : initial .decision (some C) T=c:=same_origin C A T hC hA
  have hrun : Runs A F c t mid:=generated_run_at G F T g hg gr
  have ht : 0<t := by have h:=gr.1; dsimp [t,generatedTime]; omega
  have hi:=PaperI.Native.initial_inv .decision (some A) F T
  have hmid:=run_inv A F c mid T 0 t hA hi hrun
  have hk : g.key.length≤T:=Nat.le_trans (Nat.le_max_left _ _) gr.2.1
  have hh:=common_bounds g.key F
  have hiR : PaperI.Native.Inv .decision (some resetCode) F T t
      (Comparator.cfg g.key T 0 j (j+1)) :=
    inv_replace_state A resetCode F T t 0 mid (by simpa only [Nat.zero_add] using hmid) (Nat.zero_le _)
  by_cases he:g.key=F
  · have hT' : ¬checkOK P p → ¬checkOK R r →
        ∃ z, Runs D F (initial .decision (some D) T) u z ∧ z.state=(if b then D.q else D.q+1) :=
      fun h1 h2=>hTail (Or.inr ⟨he,h1,h2⟩)
    obtain ⟨z,hP,hz⟩:=pBlock_run P R D F T u p r b hp hr hd (pr he) (rr he) hT'
    have hclean:=cleanThen_run (pBlock P R D) g.key F T t j (Ptime P R p r u) z
      (pBlock_legal P R D hp hr hd) hk (by dsimp [j]; omega) hh.2 hiR hP
    -- Actual match entry of B is at its own state zero.
    have hiB : PaperI.Native.Inv .decision (some B) F T (0+t) {mid with state:=0} :=
      inv_replace_state A B F T _ 0 mid hmid (Nat.zero_le _)
    have hres : Runs B F {mid with state:=0} (matchCleanup g F+Ptime P R p r u)
        (shiftConfig resetCode.q (shiftConfig moveCode.q z)) := by
      simpa [matchCleanup,Nat.add_assoc,j,mid] using hclean
    have hterm := run_branch_then A B F c mid _ T 0 t _ 0 (missOffset P R) 0 hA hB hi ht hrun
      (Or.inl ⟨by simp [mid,Comparator.cfg,he],rfl⟩) hres hiB
    refine ⟨shiftConfig A.q (shiftConfig resetCode.q (shiftConfig moveCode.q z)),?_,?_⟩
    · change Runs C F (initial .decision (some C) T) (stageTime P R g p r F u) _
      rw [hinit,stageTime,if_pos he]
      exact hterm
    · rw [stageAnswer,if_pos he]
      change A.q+(resetCode.q+(moveCode.q+z.state))=
        (if Panswer P R p r b then A.q+B.q else A.q+B.q+1)
      have hBq : B.q=resetCode.q+(moveCode.q+(pBlock P R D).q) := rfl
      rw [hz,hBq]
      split <;> omega
  · obtain ⟨z,hD,hz⟩:=hTail (Or.inl he)
    have hclean:=cleanThen_run D g.key F T t j u z hd hk (by dsimp [j]; omega) hh.2 hiR hD
    have hiM : PaperI.Native.Inv .decision (some (missTail D)) F T t
      (Comparator.cfg g.key T 0 j (j+1)) :=
      inv_replace_state A (missTail D) F T t 0 mid (by simpa only [Nat.zero_add] using hmid) (Nat.zero_le _)
    have hMrun : Runs (missTail D) F (Comparator.cfg g.key T 0 j (j+1))
        (matchCleanup g F+u) (shiftConfig 4 z) := by
      simpa [j,matchCleanup,Nat.add_assoc,shift_twice,resetCode,moveCode] using hclean
    have hskip:=miss_suffix_run P R D F T t _ _ _ hp hr hd hiM hMrun
    have hentry : shiftConfig (missOffset P R) (Comparator.cfg g.key T 0 j (j+1)) =
          {mid with state:=missOffset P R} := rfl
    rw [hentry] at hskip
    have hiB : PaperI.Native.Inv .decision (some B) F T (0+t) {mid with state:=missOffset P R} :=
      inv_replace_state A B F T _ _ mid hmid (by change missOffset P R≤(matchBlock P R D).q+1; rw [matchBlock_q]; omega)
    have hterm := run_branch_then A B F c mid _ T 0 t _ 0 (missOffset P R) (missOffset P R)
      hA hB hi ht hrun (Or.inr ⟨by simp [mid,Comparator.cfg,he],rfl⟩) hskip hiB
    refine ⟨shiftConfig A.q (shiftConfig (missOffset P R) (shiftConfig 4 z)),?_,?_⟩
    · change Runs C F (initial .decision (some C) T) (stageTime P R g p r F u) _
      rw [hinit,stageTime,if_neg he]
      exact hterm
    · rw [stageAnswer,if_neg he]
      change A.q+(missOffset P R+(4+z.state))=(if b then A.q+B.q else A.q+B.q+1)
      rw [hz,matchBlock_q,missTail_q]
      cases b <;> simp <;> omega

#print axioms dynamicStage_run
end ATG.PaperII.DynamicStages

namespace ATG.PaperII.DynamicStages
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove ATG.PaperII.FiniteList ATG.PaperII.GeneratedList

structure Stage where
  generator : Code
  positive : Code
  negative : Code
structure StageReport where
  gen : Report
  pos : CheckReport
  neg : CheckReport

abbrev Spec := Stage×StageReport

def legalStage (e : Stage) : Prop :=
  Legal .decision e.generator ∧ Legal .decision e.positive ∧ Legal .decision e.negative

def readyStage (e : Stage) (r : StageReport) (F : Bits) (T : Nat) : Prop :=
  ready e.generator F T r.gen ∧
  (r.gen.key=F→checkReady e.positive F T r.pos) ∧
  (r.gen.key=F→¬checkOK e.positive r.pos→checkReady e.negative F T r.neg)

def wantContinue (s : Spec) (F : Bits) : Prop :=
  continues s.1.positive s.1.negative s.2.gen s.2.pos s.2.neg F
instance (s : Spec) (F : Bits) : Decidable (wantContinue s F) :=
  inferInstanceAs (Decidable (_∨(_∧_∧_)))

def compiled (default : Bool) : List Stage→Code
  | [] => terminalCode default
  | e::es => dynamicStage e.generator e.positive e.negative (compiled default es)

def emitted (default : Bool) (ss : List Spec) : Code := compiled default (ss.map Prod.fst)

def allLegal (ss : List Spec) : Prop := ∀ s∈ss,legalStage s.1
def visitedReady (F : Bits) (T : Nat) : List Spec→Prop
  | [] => True
  | s::ss => readyStage s.1 s.2 F T ∧ (wantContinue s F→visitedReady F T ss)

def listTime (F : Bits) : List Spec→Nat
  | [] => 1
  | s::ss => stageTime s.1.positive s.1.negative s.2.gen s.2.pos s.2.neg F (listTime F ss)
def lookup (default : Bool) (F : Bits) : List Spec→Bool
  | [] => default
  | s::ss => stageAnswer s.1.positive s.1.negative s.2.gen s.2.pos s.2.neg F (lookup default F ss)

theorem compiled_legal (default : Bool) (ss : List Spec) (hl : allLegal ss) :
    Legal .decision (emitted default ss) := by
  induction ss with
  | nil => exact terminalCode_legal default
  | cons s ss ih =>
    have h:=hl s (by simp)
    exact dynamicStage_legal _ _ _ _ h.1 h.2.1 h.2.2
      (ih (fun x hx=>hl x (List.mem_cons_of_mem _ hx)))

theorem emitted_ignores_reports (default : Bool) (ss tt : List Spec)
    (h : ss.map Prod.fst=tt.map Prod.fst) : emitted default ss=emitted default tt := by
  unfold emitted; rw [h]

theorem compiled_parse (default : Bool) (ss : List Spec) (hl : allLegal ss) :
    parseMarked .decision (markedCode .decision (emitted default ss))=some (emitted default ss) :=
  serialize_exact _ _ (compiled_legal default ss hl)

theorem list_run (default : Bool) (ss : List Spec) (F : Bits) (T : Nat)
    (hl : allLegal ss) (hr : visitedReady F T ss) :
    ∃ z, Runs (emitted default ss) F (initial .decision (some (emitted default ss)) T)
      (listTime F ss) z ∧
      z.state=(if lookup default F ss then (emitted default ss).q else (emitted default ss).q+1) := by
  induction ss with
  | nil => exact terminalCode_run default F T
  | cons s ss ih =>
    have h:=hl s (by simp)
    have ht : allLegal ss:=fun x hx=>hl x (List.mem_cons_of_mem _ hx)
    have hv:=hr.1
    exact dynamicStage_run s.1.generator s.1.positive s.1.negative (emitted default ss)
      F T (listTime F ss) s.2.gen s.2.pos s.2.neg (lookup default F ss)
      h.1 h.2.1 h.2.2 (compiled_legal default ss ht)
      hv.1 hv.2.1 hv.2.2 (fun h=>ih ht (hr.2 h))

def stateBudget : List Stage→Nat
  | [] => 1
  | e::es => e.generator.q+e.positive.q+e.negative.q+25+stateBudget es

theorem states_exact (default : Bool) (es : List Stage) :
    (compiled default es).q=stateBudget es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [compiled,dynamicStage_q,stateBudget,ih]

theorem marked_size (default : Bool) (ss : List Spec) (hl : allLegal ss) :
    let q:=stateBudget (ss.map Prod.fst)
    (markedCode .decision (emitted default ss)).length≤q+2+972*q*(q+24) := by
  intro q
  have hs : (emitted default ss).q=q:=states_exact default (ss.map Prod.fst)
  rw [serialize_length _ _ (compiled_legal default ss hl),hs,decision_scans,rowWidth]
  have hw : width q≤q+2 := by have := Nat.log2_le_self (q+1); unfold width; omega
  rw [Nat.mul_comm q 972]
  change q+2+(972*q)*(width q+22)≤_
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (972*q) (by omega)) _

/-- On an actual failure report, both contiguous work words are bounded
by the genuine checker elapsed time, from the previous checked unvisited
blank invariant. No new resource hypothesis is imposed. -/
theorem check_failure_lengths (C : Code) (F : Bits) (T : Nat) (r : CheckReport)
    (hc : Legal .decision C) (h : checkReady C F T r) (hn : ¬checkOK C r) :
    K r.key r.old≤r.ticks := by
  have ⟨_,hT,he⟩:=check_failed_layout C F T r h hn
  have hb:=terminal_blank C F T r.ticks hc
  rw [h.2.1.1] at hb
  have hk : r.key.length≤T:=Nat.le_trans (Nat.le_max_left _ _) hT
  have ho : r.old.length≤T:=Nat.le_trans (Nat.le_max_right _ _) hT
  apply Nat.max_le.mpr
  constructor
  · apply Nat.le_of_not_gt
    intro hj
    have hzero:=hb 1 r.ticks (Nat.le_refl _)
    have hz : (r.last.workCells.getD 1 []).getD r.ticks 0=0:=hzero
    have he' : r.last.workCells=(initialCfg r.key r.old T).workCells:=by simpa only using congrArg (fun c : Config => c.workCells) he
    rw [he'] at hz
    change (tab T (symbol r.key)).getD r.ticks 0=0 at hz
    rw [tab_get _ _ _ (by omega)] at hz
    exact symbol_some _ _ hj hz
  · apply Nat.le_of_not_gt
    intro hj
    have hzero:=hb 0 r.ticks (Nat.le_refl _)
    have hz : (r.last.workCells.getD 0 []).getD r.ticks 0=0:=hzero
    have he' : r.last.workCells=(initialCfg r.key r.old T).workCells:=by simpa only using congrArg (fun c : Config => c.workCells) he
    rw [he'] at hz
    change (tab T (symbol r.old)).getD r.ticks 0=0 at hz
    rw [tab_get _ _ _ (by omega)] at hz
    exact symbol_some _ _ hj hz

theorem cleanup_bound (key old : Bits) (t : Nat) (h : K key old≤t) :
    cleanupTime key old≤4*t+6 := by
  have hk : key.length≤t:=Nat.le_trans (Nat.le_max_left _ _) h
  have hh : move_time [] key=2*key.length+3:=by simp [move_time,K]
  unfold cleanupTime
  rw [hh]
  unfold move_time
  omega

/-- Charge only routines actually reached by execution: P on a key match,
R only after P failure, and later stages only after a real continue. -/
def stageBound (s : Spec) (F : Bits) : Nat :=
  7*s.2.gen.ticks+10+
    (if s.2.gen.key=F then
        5*s.2.pos.ticks+6+(if checkOK s.1.positive s.2.pos then 0 else 5*s.2.neg.ticks+6)
     else 0)

def visitedBound (F : Bits) : List Spec→Nat
  | [] => 1
  | s::ss => stageBound s F+(if wantContinue s F then visitedBound F ss else 0)

theorem Rtime_bound (R : Code) (F : Bits) (T tail : Nat) (r : CheckReport)
    (hr : Legal .decision R) (h : checkReady R F T r) :
    Rtime R r tail≤5*r.ticks+6+(if checkOK R r then 0 else tail) := by
  by_cases hOK:checkOK R r
  · rw [Rtime,if_pos hOK,if_pos hOK]; omega
  · rw [Rtime,if_neg hOK,if_neg hOK]
    have hC:=cleanup_bound r.key r.old r.ticks (check_failure_lengths R F T r hr h hOK)
    omega

theorem actual_elapsed_bound (F : Bits) (T : Nat) (ss : List Spec)
    (hl : allLegal ss) (hr : visitedReady F T ss) :
    listTime F ss≤visitedBound F ss := by
  induction ss with
  | nil => change 1≤1; decide
  | cons s ss ih =>
    rcases s with ⟨e,r⟩
    have hL:=hl (e,r) (by simp)
    have hR:=hr.1
    have hg := ready_lengths e.generator F T r.gen hL.1 hR.1
    have hk : r.gen.key.length≤r.gen.ticks:=Nat.le_trans (Nat.le_max_left _ _) hg
    have hM:=moveCompare_elapsed r.gen.key r.gen.old F
    have hC:=(common_bounds r.gen.key F).1
    have hm : move_time [] r.gen.key=2*r.gen.key.length+3 := by simp [move_time,K]
    have hgen : generatedTime r.gen F+matchCleanup r.gen F≤7*r.gen.ticks+10 := by
      unfold generatedTime matchCleanup
      rw [hm]
      omega
    by_cases hEq:r.gen.key=F
    · have hp:=hR.2.1 hEq
      by_cases hpOK:checkOK e.positive r.pos
      · have hc : ¬wantContinue (e,r) F := by simp [wantContinue,continues,hEq,hpOK]
        simp only [listTime,stageTime,hEq,if_pos,Ptime,hpOK,visitedBound,stageBound,hc,ite_false]
        omega
      · have hCp:=cleanup_bound r.pos.key r.pos.old r.pos.ticks
          (check_failure_lengths e.positive F T r.pos hL.2.1 hp hpOK)
        have hNr:=hR.2.2 hEq hpOK
        have hRt:=Rtime_bound e.negative F T (listTime F ss) r.neg hL.2.2 hNr
        by_cases hrOK:checkOK e.negative r.neg
        · have hc : ¬wantContinue (e,r) F := by simp [wantContinue,continues,hEq,hpOK,hrOK]
          simp only [hrOK,if_pos] at hRt
          simp only [listTime,stageTime,hEq,if_pos,Ptime,hpOK,ite_false,visitedBound,stageBound,hc]
          omega
        · have hc : wantContinue (e,r) F := Or.inr ⟨hEq,hpOK,hrOK⟩
          have ht:=ih (fun x hx=>hl x (List.mem_cons_of_mem _ hx)) (hr.2 hc)
          simp only [hrOK,ite_false] at hRt
          simp only [listTime,stageTime,hEq,if_pos,Ptime,hpOK,ite_false,visitedBound,stageBound,hc]
          omega
    · have hc : wantContinue (e,r) F:=Or.inl hEq
      have ht:=ih (fun x hx=>hl x (List.mem_cons_of_mem _ hx)) (hr.2 hc)
      simp only [listTime,stageTime,hEq,ite_false,visitedBound,stageBound,hc,if_pos]
      omega

#print axioms compiled_legal
#print axioms emitted_ignores_reports
#print axioms compiled_parse
#print axioms list_run
#print axioms states_exact
#print axioms marked_size
#print axioms check_failure_lengths
#print axioms cleanup_bound
#print axioms Rtime_bound
#print axioms actual_elapsed_bound
end ATG.PaperII.DynamicStages

namespace ATG.PaperII.DynamicStages
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove ATG.PaperII.FiniteList ATG.PaperII.GeneratedList

theorem listTime_pos (F : Bits) (ss : List Spec) : 0<listTime F ss := by
  cases ss with
  | nil => change 0<1; decide
  | cons s ss =>
    unfold listTime stageTime generatedTime compareMoveTime move_time elapsed
    omega

/-- Actual whole native first-terminal history and ordinary capped clock.
Readiness is required only at visited generator/checker calls, with real
physical cleanup data for a failed checker. No SAT truth is assumed. -/
theorem list_terminal (default : Bool) (ss : List Spec) (F : Bits)
    (hl : allLegal ss) (hr : visitedReady F (listTime F ss) ss)
    (d : Nat) (hd : 0<d) (hc : listTime F ss≤(F.length+2)^d) :
    ∃ Z z W vals, Term (emitted default ss) F d (listTime F ss) Z vals ∧
      checkPackedTrace .decision (markedCode .decision (emitted default ss))
        (mark F) (listTime F ss) z=true ∧
      checkPackedClock (F.length+2) (listTime F ss) d W=true ∧
      (Z.getD (listTime F ss) (initial .decision (some (emitted default ss)) (listTime F ss))).state=
        if lookup default F ss then (emitted default ss).q else (emitted default ss).q+1 := by
  let t:=listTime F ss
  let C:=emitted default ss
  let c:=initial .decision (some C) t
  let Z:=tr C F c t
  obtain ⟨z,hz,hv⟩:=list_run default ss F t hl hr
  have hcheck : checkRows .decision (some C) F t Z=true :=
    (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have hp:=compiled_parse default ss hl
  have hpack:=checked_packed_roundtrip_valid hp hcheck
  have hlast : (Z.getD t c).state=if lookup default F ss then C.q else C.q+1 := by
    change (endAt C F c t).state=_
    rw [hz.1]
    exact hv
  have hfirst : firstTerminalRows .decision C F t Z :=
    ⟨(checkRows_exact _ _ _ _ _).mp hcheck,listTime_pos F ss,hz.2,
      by rw [hlast]; by_cases he:lookup default F ss=true <;> simp [he]⟩
  obtain ⟨vals,hterm⟩:=(term_clock_exact C F d t Z).mpr ⟨hd,hfirst,hc⟩
  obtain ⟨W,hW⟩:=packedClock_exists (by omega) (listTime_pos F ss) hc
  exact ⟨Z,_,W,vals,hterm,hpack,hW,hlast⟩

theorem list_terminal_budget (default : Bool) (ss : List Spec) (F : Bits)
    (hl : allLegal ss) (hr : visitedReady F (listTime F ss) ss)
    (d : Nat) (hd : 0<d) (hc : visitedBound F ss≤(F.length+2)^d) :
    ∃ Z z W vals, Term (emitted default ss) F d (listTime F ss) Z vals ∧
      checkPackedTrace .decision (markedCode .decision (emitted default ss))
        (mark F) (listTime F ss) z=true ∧
      checkPackedClock (F.length+2) (listTime F ss) d W=true ∧
      (Z.getD (listTime F ss) (initial .decision (some (emitted default ss)) (listTime F ss))).state=
        if lookup default F ss then (emitted default ss).q else (emitted default ss).q+1 :=
  list_terminal default ss F hl hr d hd
    (Nat.le_trans (actual_elapsed_bound F (listTime F ss) ss hl hr) hc)

#print axioms listTime_pos
#print axioms list_terminal
#print axioms list_terminal_budget
end ATG.PaperII.DynamicStages
