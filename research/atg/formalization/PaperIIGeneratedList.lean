import PaperIIFiniteList
set_option maxRecDepth 10000
namespace ATG.PaperII.GeneratedList
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove ATG.PaperII.FiniteList

abbrev Bits := PaperI.Native.Bits
structure Report where
  key : Bits
  old : Bits
  ticks : Nat
structure Entry where
  generator : Code
  hit : Bool

def ready (G : Code) (F : Bits) (T : Nat) (r : Report) : Prop :=
  0<r.ticks ∧ K r.key r.old≤T ∧ Runs G F (initial .decision (some G) T) r.ticks
    (shiftConfig G.q (initialCfg r.key r.old T))

def generatedTime (r : Report) (F : Bits) := r.ticks+compareMoveTime r.key r.old F

theorem generated_run_at (G : Code) (F : Bits) (T : Nat) (r : Report)
    (hG : Legal .decision G) (h : ready G F T r) :
    Runs (generatedComposite G) F (initial .decision (some (generatedComposite G)) T)
      (generatedTime r F)
      (Comparator.cfg r.key T (if r.key=F then (generatedComposite G).q
        else (generatedComposite G).q+1) (common r.key F) (common r.key F+1)) := by
  rcases h with ⟨hn,hT,hRun⟩
  let n:=r.ticks
  let t:=compareMoveTime r.key r.old F
  let C:=generatedComposite G
  let c:=initial .decision (some C) T
  let P:=tr G F (initial .decision (some G) T) n
  let S:=compareMoveTrace r.key r.old F T
  have hwhole : tr C F c (n+t)=(P.map (branchCfg G.q G.q G.q)).take n ++
      S.map (shiftConfig G.q) :=
    generatedComposite_chain G r.key r.old F n T hG hT hn hRun.2 hRun.1
  have hP : P.length=n+1 := makeChain_length _ _ _
  have hL : ((P.map (branchCfg G.q G.q G.q)).take n).length=n := by
    simp [List.length_take,hP]
  have hS : S.length=t+1 := makeChain_length _ _ _
  have hleft (j:Nat) (hj:j<n) :
      (tr C F c (n+t)).getD j c=
        branchCfg G.q G.q G.q (P.getD j (initial .decision (some G) T)) := by
    rw [hwhole,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),List.getElem?_take]
    simp [hj,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : j<P.length)]
  have hright (j:Nat) (hj:j≤t) :
      (tr C F c (n+t)).getD (n+j) c=shiftConfig G.q (S.getD j (initialCfg r.key r.old T)) := by
    rw [hwhole,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hL,Nat.add_sub_cancel_left]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : j<S.length)]
  constructor
  · change (tr C F c (n+t)).getD (n+t) c=_
    rw [hright t (Nat.le_refl _)]
    change shiftConfig G.q ((compareMoveTrace r.key r.old F T).getD
      (compareMoveTime r.key r.old F) (initialCfg r.key r.old T))=_
    rw [moveCompare_last_config r.key r.old F T hT]
    by_cases he:r.key=F <;> simp [generatedComposite,branchCode,shiftConfig,Comparator.cfg,he,Nat.add_assoc]
  · intro j hj
    change ((tr C F c (n+t)).getD j c).state<C.q
    by_cases hpre:j<n
    · rw [hleft j hpre,branch_live_id _ _ _ _ (hRun.2 j hpre)]
      have hh:=hRun.2 j hpre
      change (P.getD j (initial .decision (some G) T)).state<G.q+moveCompareCode.q
      exact Nat.lt_of_lt_of_le hh (Nat.le_add_right _ _)
    · have hpost:j-n<t := by dsimp [generatedTime,n,t] at *; omega
      rw [show j=n+(j-n) by omega,hright _ (by omega)]
      change G.q+(S.getD (j-n) (initialCfg r.key r.old T)).state<G.q+moveCompareCode.q
      exact Nat.add_lt_add_left (moveCompare_live r.key r.old F T _ hT hpost) _

def generatedStage (e : Entry) (D : Code) : Code :=
  branchCode (generatedComposite e.generator) (cleanThen D)
    (if e.hit then (cleanThen D).q else (cleanThen D).q+1) 0

def compiled (default : Bool) : List Entry→Code
  | [] => terminalCode default
  | e::es => generatedStage e (compiled default es)

abbrev Spec := Entry×Report
def specCode (default : Bool) (ss : List Spec) : Code :=
  compiled default (ss.map Prod.fst)
def allLegal (ss : List Spec) : Prop := ∀ s∈ss, Legal .decision s.1.generator
def visitedReady (F : Bits) (T : Nat) : List Spec→Prop
  | [] => True
  | (e,r)::ss => ready e.generator F T r ∧ (r.key≠F → visitedReady F T ss)
def lookup (default : Bool) (F : Bits) : List Spec→Bool
  | [] => default
  | (e,r)::ss => if r.key=F then e.hit else lookup default F ss
def listTime (F : Bits) : List Spec→Nat
  | [] => 1
  | (_,r)::ss =>
    if r.key=F then generatedTime r F
    else generatedTime r F+(common r.key F+2+(move_time [] r.key+listTime F ss))

theorem stage_legal (e : Entry) (D : Code) (he : Legal .decision e.generator)
    (hd : Legal .decision D) : Legal .decision (generatedStage e D) := by
  apply branch_legal_wide _ _ _ _ (generatedComposite_legal _ he) (cleanThen_legal D hd)
  · split <;> omega
  · omega

theorem spec_legal (default : Bool) (ss : List Spec) (h : allLegal ss) :
    Legal .decision (specCode default ss) := by
  induction ss with
  | nil => exact terminalCode_legal default
  | cons s ss ih =>
    rcases s with ⟨e,r⟩
    exact stage_legal e (specCode default ss) (h (e,r) (by simp))
      (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)))

theorem code_ignores_reports (default : Bool) (ss tt : List Spec)
    (h : ss.map Prod.fst=tt.map Prod.fst) : specCode default ss=specCode default tt := by
  unfold specCode
  rw [h]

theorem list_run (default : Bool) (ss : List Spec) (F : Bits) (T : Nat)
    (hl : allLegal ss) (hr : visitedReady F T ss) :
    ∃ z, Runs (specCode default ss) F (initial .decision (some (specCode default ss)) T)
      (listTime F ss) z ∧
      z.state=(if lookup default F ss then (specCode default ss).q else (specCode default ss).q+1) := by
  induction ss with
  | nil => exact terminalCode_run default F T
  | cons s ss ih =>
    rcases s with ⟨e,r⟩
    let A:=generatedComposite e.generator
    let D:=specCode default ss
    let B:=cleanThen D
    let C:=generatedStage e D
    let a:=initial .decision (some A) T
    let t:=generatedTime r F
    let j:=common r.key F
    let mid:=Comparator.cfg r.key T (if r.key=F then A.q else A.q+1) j (j+1)
    have hG : Legal .decision e.generator:=hl (e,r) (by simp)
    have hTail : allLegal ss := fun x hx=>hl x (List.mem_cons_of_mem _ hx)
    have hR : ready e.generator F T r := hr.1
    have hk : r.key.length≤T := by have hh:=hR.2.1; unfold K at hh; omega
    have hA : Legal .decision A := generatedComposite_legal _ hG
    have hD : Legal .decision D := spec_legal default ss hTail
    have hB : Legal .decision B := cleanThen_legal D hD
    have hC : Legal .decision C := stage_legal e D hG hD
    have hinit : initial .decision (some C) T=a := same_origin C A T hC hA
    have hrun : Runs A F a t mid := generated_run_at e.generator F T r hG hR
    have ht : 0<t := by have hh:=hR.1; dsimp [t,generatedTime]; omega
    have hAi := PaperI.Native.initial_inv .decision (some A) F T
    by_cases he:r.key=F
    · let y:=if e.hit then B.q else B.q+1
      have hres := run_exit A B F a mid T 0 t y 0 hA hAi ht hrun
      refine ⟨branchCfg A.q (A.q+y) (A.q+0) mid,?_,?_⟩
      · change Runs C F (initial .decision (some C) T) (listTime F ((e,r)::ss)) _
        rw [hinit,listTime,if_pos he]
        exact hres
      · change (branchCfg A.q (A.q+y) (A.q+0) mid).state =
          (if lookup default F ((e,r)::ss) then C.q else C.q+1)
        rw [lookup,if_pos he]
        change (branchCfg A.q (A.q+y) (A.q+0) mid).state =
          (if e.hit then A.q+B.q else A.q+B.q+1)
        cases hh:e.hit <;> simp [branchCfg,branchDest,mid,Comparator.cfg,he,y,hh,Nat.add_assoc]
    · obtain ⟨z,hz,hval⟩ := ih hTail (hr.2 he)
      have hh:=common_bounds r.key F
      have hiR : PaperI.Native.Inv .decision (some resetCode) F T t (Comparator.cfg r.key T 0 j (j+1)) := by
        have hv:=run_inv A F a mid T 0 t hA hAi hrun
        exact inv_replace_state A resetCode F T t 0 mid (by simpa only [Nat.zero_add] using hv) (Nat.zero_le _)
      have hclean:=cleanThen_run D r.key F T t j (listTime F ss) z hD hk
        (by dsimp [j]; omega) hh.2 hiR hz
      have hiB : PaperI.Native.Inv .decision (some B) F T (0+t) {mid with state:=0} :=
        inv_replace_state A B F T (0+t) 0 mid (run_inv A F a mid T 0 t hA hAi hrun) (Nat.zero_le _)
      let y:=if e.hit then B.q else B.q+1
      have hmiss : mid.state=A.q+1 ∧ (0:Nat)=0 := by simp [mid,Comparator.cfg,he]
      have hnext : Runs B F {mid with state:=0}
        (j+2+(move_time [] r.key+listTime F ss))
        (shiftConfig resetCode.q (shiftConfig moveCode.q z)):=hclean
      have htotal := run_branch_then A B F a mid _ T 0 t _ y 0 0 hA hB hAi ht hrun
        (Or.inr hmiss) hnext hiB
      refine ⟨shiftConfig A.q (shiftConfig resetCode.q (shiftConfig moveCode.q z)),?_,?_⟩
      · change Runs C F (initial .decision (some C) T) (listTime F ((e,r)::ss)) _
        rw [hinit,listTime,if_neg he]
        exact htotal
      · change (shiftConfig A.q (shiftConfig resetCode.q (shiftConfig moveCode.q z))).state =
          (if lookup default F ((e,r)::ss) then C.q else C.q+1)
        rw [lookup,if_neg he]
        change A.q+(resetCode.q+(moveCode.q+z.state)) =
          (if lookup default F ss then A.q+B.q else A.q+B.q+1)
        have hv : z.state=(if lookup default F ss then D.q else D.q+1):=hval
        have hBq : B.q=resetCode.q+(moveCode.q+D.q) := rfl
        rw [hv,hBq]
        split <;> omega

#print axioms generated_run_at
#print axioms stage_legal
#print axioms spec_legal
#print axioms code_ignores_reports
#print axioms list_run
end ATG.PaperII.GeneratedList

namespace ATG.PaperII.GeneratedList
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove ATG.PaperII.FiniteList

def stateBudget : List Entry→Nat
  | [] => 1
  | e::es => e.generator.q+9+stateBudget es

theorem states_exact (default : Bool) (es : List Entry) :
    (compiled default es).q=stateBudget es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [compiled,generatedStage,generatedComposite,cleanThen,eraseThen,branchCode,
      moveCompareCode,moveCode,code,resetCode,stateBudget,ih]
    omega

theorem marked_size (default : Bool) (ss : List Spec) (h : allLegal ss) :
    let q:=stateBudget (ss.map Prod.fst)
    (markedCode .decision (specCode default ss)).length≤q+2+972*q*(q+24) := by
  intro q
  have hs : (specCode default ss).q=q := states_exact default (ss.map Prod.fst)
  rw [serialize_length _ _ (spec_legal default ss h),hs,decision_scans,rowWidth]
  have hw : width q≤q+2 := by have := Nat.log2_le_self (q+1); unfold width; omega
  rw [Nat.mul_comm q 972]
  change q+2+(972*q)*(width q+22)≤_
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (972*q) (by omega)) _

def timeBudget : List Spec→Nat
  | [] => 1
  | (_,r)::ss => 7*r.ticks+10+timeBudget ss

/-- The stage overhead is linear in the genuine reported generator
elapsed times whenever the key and old-word lengths are within those
times. The latter is a standard true-origin blank-cell invariant
obligation, not assumed to be a resource theorem of FP. -/
theorem elapsed_budget (F : Bits) (ss : List Spec)
    (h : ∀ s∈ss,K s.2.key s.2.old≤s.2.ticks) : listTime F ss≤timeBudget ss := by
  induction ss with
  | nil => change 1≤1; decide
  | cons s ss ih =>
    rcases s with ⟨e,r⟩
    have hk : K r.key r.old≤r.ticks := h (e,r) (by simp)
    have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    have hb:=common_bounds r.key F
    have ho:=moveCompare_elapsed r.key r.old F
    have hkey : r.key.length≤r.ticks := Nat.le_trans (Nat.le_max_left _ _) hk
    by_cases he:r.key=F
    · rw [listTime,timeBudget,if_pos he]
      unfold generatedTime
      omega
    · rw [listTime,timeBudget,if_neg he]
      have hmove : move_time [] r.key=2*r.key.length+3 := by simp [move_time,K]
      rw [hmove]
      unfold generatedTime
      omega

theorem listTime_pos (F : Bits) (ss : List Spec) : 0<listTime F ss := by
  cases ss with
  | nil => change 0<1; decide
  | cons s ss =>
    rcases s with ⟨e,r⟩
    unfold listTime generatedTime compareMoveTime move_time elapsed
    split <;> omega

/-- The actual code is independent of reports; at the actual elapsed
horizon, genuine physical readiness of every visited generator supplies
the full native terminal history. -/
theorem list_terminal (default : Bool) (ss : List Spec) (F : Bits)
    (hl : allLegal ss) (hr : visitedReady F (listTime F ss) ss)
    (d : Nat) (hd : 0<d) (hc : listTime F ss≤(F.length+2)^d) :
    ∃ Z z W vals, Term (specCode default ss) F d (listTime F ss) Z vals ∧
      checkPackedTrace .decision (markedCode .decision (specCode default ss))
        (mark F) (listTime F ss) z=true ∧
      checkPackedClock (F.length+2) (listTime F ss) d W=true ∧
      (Z.getD (listTime F ss) (initial .decision (some (specCode default ss)) (listTime F ss))).state=
        if lookup default F ss then (specCode default ss).q else (specCode default ss).q+1 := by
  let t:=listTime F ss
  let C:=specCode default ss
  let c:=initial .decision (some C) t
  let Z:=tr C F c t
  obtain ⟨z,hz,hv⟩:=list_run default ss F t hl hr
  have hcheck : checkRows .decision (some C) F t Z=true :=
    (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have hp:=serialize_exact _ _ (spec_legal default ss hl)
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

#print axioms states_exact
#print axioms marked_size
#print axioms elapsed_budget
#print axioms listTime_pos
#print axioms list_terminal
end ATG.PaperII.GeneratedList

namespace ATG.PaperII.GeneratedList
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove ATG.PaperII.FiniteList

/-- Work cells at or beyond the elapsed time have never been written,
because the actual heads start at origin and move by at most one. -/
def BlankFrom (c : Config) (i : Nat) : Prop :=
  ∀ k j, i≤j → (c.workCells.getD k []).getD j 0=0

theorem initial_blank (G : Code) (T : Nat) :
    BlankFrom (initial .decision (some G) T) 0 := by
  intro k j _
  by_cases hk:k<tapes Kind.decision
  · simp [initial,List.getD_eq_getElem?_getD,hk]
    rw [List.getElem?_replicate]
    split <;> rfl
  · simp [initial,List.getD_eq_getElem?_getD,hk]

theorem step_blank (G : Code) (F : Bits) (T i : Nat) (c : Config)
    (hi : PaperI.Native.Inv .decision (some G) F T i c) (hb : BlankFrom c i) :
    BlankFrom (step .decision (some G) F c) (i+1) := by
  intro k j hj
  by_cases hs:c.state<G.q
  · rw [step,if_pos hs]
    by_cases hk:k<tapes Kind.decision
    · have hh : c.workHeads.getD k 0≤i := hi.2.2.2.1 _ (getD_mem (by rw [hi.2.2.1]; exact hk))
      have hne : c.workHeads.getD k 0≠j := by omega
      simp only [applyRow,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hk,
        Option.map_some,Option.getD_some,List.getElem?_set]
      have hne' : c.workHeads[k]?.getD 0≠j := by simpa only [List.getD_eq_getElem?_getD] using hne
      rw [if_neg hne']
      simpa only [List.getD_eq_getElem?_getD] using hb k j (by omega)
    · simp [applyRow,List.getD_eq_getElem?_getD,hk]
  · rw [terminal_frozen (Nat.le_of_not_gt hs)]
    exact hb k j (by omega)

theorem terminal_blank (G : Code) (F : Bits) (T t : Nat) (hG : Legal .decision G) :
    BlankFrom (endAt G F (initial .decision (some G) T) t) t := by
  induction t with
  | zero => exact initial_blank G T
  | succ t ih =>
    have hi := trajectory_inv G F (initial .decision (some G) T) T 0 t hG
      (PaperI.Native.initial_inv .decision (some G) F T)
    have hi' : PaperI.Native.Inv .decision (some G) F T t
      (endAt G F (initial .decision (some G) T) t) := by simpa only [Nat.zero_add] using hi
    have hh := step_blank G F T t _ hi' ih
    unfold endAt tr
    rw [show t+1=t+1 by rfl,makeChain_splice]
    have hl : ((makeChain (step .decision (some G) F) (initial .decision (some G) T)
      t).take t).length=t := by simp [List.length_take,makeChain_length]
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hl,Nat.add_sub_cancel_left]
    simpa [makeChain,endAt,tr] using hh

/-- Real key/old lengths are bounded by genuine generator elapsed time. -/
theorem ready_lengths (G : Code) (F : Bits) (T : Nat) (r : Report)
    (hG : Legal .decision G) (h : ready G F T r) :
    K r.key r.old≤r.ticks := by
  have hb:=terminal_blank G F T r.ticks hG
  rw [h.2.2.1] at hb
  have hk : r.key.length≤T := Nat.le_trans (Nat.le_max_left _ _) h.2.1
  have ho : r.old.length≤T := Nat.le_trans (Nat.le_max_right _ _) h.2.1
  apply Nat.max_le.mpr
  constructor
  · apply Nat.le_of_not_gt
    intro hj
    have hzero:=hb 1 r.ticks (Nat.le_refl _)
    change (tab T (symbol r.key)).getD r.ticks 0=0 at hzero
    rw [tab_get _ _ _ (by omega)] at hzero
    exact symbol_some _ _ hj hzero
  · apply Nat.le_of_not_gt
    intro hj
    have hzero:=hb 0 r.ticks (Nat.le_refl _)
    change (tab T (symbol r.old)).getD r.ticks 0=0 at hzero
    rw [tab_get _ _ _ (by omega)] at hzero
    exact symbol_some _ _ hj hzero

#print axioms initial_blank
#print axioms step_blank
#print axioms terminal_blank
#print axioms ready_lengths
end ATG.PaperII.GeneratedList

namespace ATG.PaperII.GeneratedList
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove ATG.PaperII.FiniteList

theorem actual_elapsed_budget (F : Bits) (T : Nat) (ss : List Spec)
    (hl : allLegal ss) (hr : visitedReady F T ss) : listTime F ss≤timeBudget ss := by
  induction ss with
  | nil => change 1≤1; decide
  | cons s ss ih =>
    rcases s with ⟨e,r⟩
    have hG : Legal .decision e.generator:=hl (e,r) (by simp)
    have hk : K r.key r.old≤r.ticks := ready_lengths e.generator F T r hG hr.1
    have hb:=common_bounds r.key F
    have ho:=moveCompare_elapsed r.key r.old F
    have hkey : r.key.length≤r.ticks := Nat.le_trans (Nat.le_max_left _ _) hk
    by_cases he:r.key=F
    · rw [listTime,timeBudget,if_pos he]
      unfold generatedTime
      omega
    · have ht := ih (fun x hx=>hl x (List.mem_cons_of_mem _ hx)) (hr.2 he)
      rw [listTime,timeBudget,if_neg he]
      have hmove : move_time [] r.key=2*r.key.length+3 := by simp [move_time,K]
      rw [hmove]
      unfold generatedTime
      omega

#print axioms actual_elapsed_budget
end ATG.PaperII.GeneratedList
