import PaperIIKeyMove

/-! Native finite controller composition. All trajectories here are
actual deterministic finite native table runs at a supplied tape horizon.
No candidate/decision outcomes are assumed outside those trajectories. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.FiniteList
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove

abbrev Bits := PaperI.Native.Bits

def tr (C : Code) (F : Bits) (c : Config) (t : Nat) :=
  makeChain (step .decision (some C) F) c t
def endAt (C : Code) (F : Bits) (c : Config) (t : Nat) :=
  (tr C F c t).getD t c
def Runs (C : Code) (F : Bits) (c : Config) (t : Nat) (z : Config) : Prop :=
  endAt C F c t=z ∧ ∀ j<t, ((tr C F c t).getD j c).state<C.q

theorem tr_length (C : Code) (F : Bits) (c : Config) (t : Nat) :
    (tr C F c t).length=t+1 := makeChain_length _ _ _

theorem run_start_live (C : Code) (F : Bits) (c z : Config) (t : Nat)
    (ht : 0<t) (h : Runs C F c t z) : c.state<C.q := by
  have hz:=h.2 0 ht
  unfold tr at hz
  rw [makeChain_getD_at _ _ _ _ _ (Nat.zero_le _)] at hz
  simpa [makeChain] using hz

theorem trajectory_inv (C : Code) (F : Bits) (c : Config) (T i t : Nat)
    (hc : Legal .decision C) (hi : PaperI.Native.Inv .decision (some C) F T i c) :
    PaperI.Native.Inv .decision (some C) F T (i+t) (endAt C F c t) := by
  induction t generalizing c i with
  | zero => simpa [endAt,tr,makeChain] using hi
  | succ t ih =>
    have hi' := inv_step (serialize_exact _ _ hc) hi
    have h' := ih (step .decision (some C) F c) (i+1) hi'
    unfold endAt tr
    change PaperI.Native.Inv .decision (some C) F T (i+(t+1))
      ((makeChain _ (step .decision (some C) F c) t).getD t c)
    rw [makeChain_getD_at _ _ c _ _ (Nat.le_refl _)]
    simpa [endAt,tr,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h'

theorem run_inv (C : Code) (F : Bits) (c z : Config) (T i t : Nat)
    (hc : Legal .decision C) (hi : PaperI.Native.Inv .decision (some C) F T i c)
    (h : Runs C F c t z) :
    PaperI.Native.Inv .decision (some C) F T (i+t) z := by
  exact h.1 ▸ trajectory_inv C F c T i t hc hi

/-- Row-list relocation with destinations either live or the actual two
terminal labels of the appended continuation. -/
theorem branch_legal_wide (C D : Code) (yes no : Nat)
    (hc : Legal .decision C) (hd : Legal .decision D) (hy : yes≤D.q+1) (hn : no≤D.q+1) :
    Legal .decision (branchCode C D yes no) := by
  refine ⟨by have := hc.1; simp [branchCode]; omega,?_,?_⟩
  · simp [branchCode,hc.2.1,hd.2.1,Nat.add_mul]
  · intro r hr
    simp only [branchCode,List.mem_append,List.mem_map] at hr
    rcases hr with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · rcases (rowOK_iff _ _ _).mp (hc.2.2 _ hr) with ⟨he,hl,ha⟩
      refine (rowOK_iff _ _ _).mpr ⟨?_,hl,ha⟩
      simp only [branchCode,branchRow,branchDest]
      by_cases h0:r.dest=C.q
      · rw [if_pos h0]; omega
      · rw [if_neg h0]
        by_cases h1:r.dest=C.q+1
        · rw [if_pos h1]; omega
        · rw [if_neg h1]; omega
    · exact shiftRow_legal _ _ _ (hd.2.2 _ hr)

def parallel (A B : Code) : Code := branchCode A B B.q (B.q+1)

theorem parallel_legal (A B : Code) (ha : Legal .decision A) (hb : Legal .decision B) :
    Legal .decision (parallel A B) :=
  branch_legal_wide _ _ _ _ ha hb (by omega) (Nat.le_refl _)

theorem run_branch_prefix (A B : Code) (F : Bits) (c z : Config) (T i t yes no : Nat)
    (ha : Legal .decision A) (hi : PaperI.Native.Inv .decision (some A) F T i c)
    (ht : 0<t) (h : Runs A F c t z) :
    tr (branchCode A B yes no) F c t=(tr A F c t).map (branchCfg A.q (A.q+yes) (A.q+no)) :=
  branch_chain A B F c yes no T i t ha hi h.2 (run_start_live _ _ _ _ _ ht h)

theorem getD_map_tr (A : Code) (F : Bits) (c d : Config) (t j : Nat)
    (f : Config→Config) (hj : j≤t) :
    ((tr A F c t).map f).getD j d=f ((tr A F c t).getD j c) := by
  have hl:=tr_length A F c t
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : j<(tr A F c t).length)]

theorem run_parallel_left (A B : Code) (F : Bits) (c z : Config) (T i t : Nat)
    (ha : Legal .decision A) (hi : PaperI.Native.Inv .decision (some A) F T i c)
    (ht : 0<t) (h : Runs A F c t z)
    (hz : z.state=A.q ∨ z.state=A.q+1) :
    Runs (parallel A B) F c t (shiftConfig B.q z) := by
  have hh:=run_branch_prefix A B F c z T i t B.q (B.q+1) ha hi ht h
  unfold Runs
  constructor
  · unfold endAt parallel
    rw [hh,getD_map_tr _ _ _ _ _ _ _ (Nat.le_refl _)]
    change branchCfg A.q (A.q+B.q) (A.q+(B.q+1)) (endAt A F c t)=_
    rw [h.1]
    rcases hz with hz|hz <;> simp [branchCfg,branchDest,shiftConfig,hz,Nat.add_comm,Nat.add_left_comm]
  · intro j hj
    unfold parallel
    rw [hh,getD_map_tr _ _ _ _ _ _ _ (by omega),branch_live_id _ _ _ _ (h.2 j hj)]
    have hh' := h.2 j hj
    change ((tr A F c t).getD j c).state<A.q+B.q
    omega

theorem run_branch_suffix (A B : Code) (F : Bits) (c z : Config) (T i t yes no : Nat)
    (ha : Legal .decision A) (hb : Legal .decision B)
    (hi : PaperI.Native.Inv .decision (some B) F T i c)
    (h : Runs B F c t z) :
    Runs (branchCode A B yes no) F (shiftConfig A.q c) t (shiftConfig A.q z) := by
  have hs:=branch_suffix_chain A B F c yes no T i t ha hb hi
  constructor
  · unfold endAt tr
    rw [hs]
    have hh:=getD_map_tr B F c (shiftConfig A.q c) t t (shiftConfig A.q) (Nat.le_refl _)
    unfold tr at hh
    rw [hh]
    change shiftConfig A.q (endAt B F c t)=_
    rw [h.1]
  · intro j hj
    unfold tr
    rw [hs]
    have hh:=getD_map_tr B F c (shiftConfig A.q c) t j (shiftConfig A.q) (by omega)
    unfold tr at hh
    rw [hh]
    change A.q+((tr B F c t).getD j c).state<A.q+B.q
    exact Nat.add_lt_add_left (h.2 j hj) _

#print axioms tr_length
#print axioms run_start_live
#print axioms trajectory_inv
#print axioms run_inv
#print axioms branch_legal_wide
#print axioms parallel_legal
#print axioms run_branch_prefix
#print axioms getD_map_tr
#print axioms run_parallel_left
#print axioms run_branch_suffix
end ATG.PaperII.FiniteList

namespace ATG.PaperII.FiniteList
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove

/-- Exact native branch composition at a checked first exit into a live
entry of the appended code. Both real component histories are retained. -/
theorem run_branch_then (A B : Code) (F : Bits) (c mid z : Config)
    (T i t u yes no entry : Nat)
    (ha : Legal .decision A) (hb : Legal .decision B)
    (hi : PaperI.Native.Inv .decision (some A) F T i c)
    (ht : 0<t) (hA : Runs A F c t mid)
    (he : (mid.state=A.q ∧ entry=yes) ∨ (mid.state=A.q+1 ∧ entry=no))
    (hB : Runs B F {mid with state:=entry} u z)
    (hiB : PaperI.Native.Inv .decision (some B) F T (i+t) {mid with state:=entry}) :
    Runs (branchCode A B yes no) F c (t+u) (shiftConfig A.q z) := by
  let C:=branchCode A B yes no
  let P:=(tr A F c t).map (branchCfg A.q (A.q+yes) (A.q+no))
  let S:=(tr B F {mid with state:=entry} u).map (shiftConfig A.q)
  have hP: tr C F c t=P := run_branch_prefix A B F c mid T i t yes no ha hi ht hA
  have hmid:(P.getD t c)=shiftConfig A.q {mid with state:=entry} := by
    unfold P
    rw [getD_map_tr _ _ _ _ _ _ _ (Nat.le_refl _)]
    change branchCfg A.q (A.q+yes) (A.q+no) (endAt A F c t)=_
    rw [hA.1]
    rcases he with ⟨h1,rfl⟩|⟨h1,rfl⟩ <;> simp [branchCfg,branchDest,shiftConfig,h1]
  have hwhole : tr C F c (t+u)=P.take t++S := by
    unfold tr
    rw [makeChain_splice]
    change (tr C F c t).take t ++ makeChain _ ((tr C F c t).getD t c) u=_
    rw [hP,hmid]
    exact congrArg (_ ++ ·) (branch_suffix_chain A B F {mid with state:=entry}
      yes no T (i+t) u ha hb hiB)
  have hlP : P.length=t+1 := by simp [P,tr_length]
  have hlS : S.length=u+1 := by simp [S,tr_length]
  have htake : (P.take t).length=t := by simp [List.length_take,hlP]
  have hleft (j : Nat) (hj : j<t) :
    (tr C F c (t+u)).getD j c=branchCfg A.q (A.q+yes) (A.q+no) ((tr A F c t).getD j c) := by
    rw [hwhole,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),List.getElem?_take]
    simp only [hj,if_pos]
    simpa only [List.getD_eq_getElem?_getD,P] using getD_map_tr A F c c t j
      (branchCfg A.q (A.q+yes) (A.q+no)) (by omega)
  have hright (j : Nat) (hj : j≤u) :
    (tr C F c (t+u)).getD (t+j) c=shiftConfig A.q
      ((tr B F {mid with state:=entry} u).getD j {mid with state:=entry}) := by
    rw [hwhole,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),htake,
      Nat.add_sub_cancel_left]
    simpa only [List.getD_eq_getElem?_getD,S] using getD_map_tr B F {mid with state:=entry} c u j
      (shiftConfig A.q) hj
  constructor
  · change (tr C F c (t+u)).getD (t+u) c=_
    rw [hright u (Nat.le_refl _)]
    change shiftConfig A.q (endAt B F {mid with state:=entry} u)=_
    rw [hB.1]
  · intro j hj
    change ((tr C F c (t+u)).getD j c).state<C.q
    by_cases hpre:j<t
    · rw [hleft j hpre,branch_live_id _ _ _ _ (hA.2 j hpre)]
      have hh:=hA.2 j hpre
      change ((tr A F c t).getD j c).state<A.q+B.q
      omega
    · have hpost:j-t<u := by omega
      rw [show j=t+(j-t) by omega,hright _ (by omega)]
      change A.q+((tr B F {mid with state:=entry} u).getD (j-t) {mid with state:=entry}).state<
        A.q+B.q
      exact Nat.add_lt_add_left (hB.2 _ hpost) _

#print axioms run_branch_then
end ATG.PaperII.FiniteList

namespace ATG.PaperII.FiniteList
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove

theorem run_exit (A B : Code) (F : Bits) (c z : Config) (T i t yes no : Nat)
    (ha : Legal .decision A) (hi : PaperI.Native.Inv .decision (some A) F T i c)
    (ht : 0<t) (h : Runs A F c t z) :
    Runs (branchCode A B yes no) F c t (branchCfg A.q (A.q+yes) (A.q+no) z) := by
  have hp:=run_branch_prefix A B F c z T i t yes no ha hi ht h
  constructor
  · unfold endAt
    rw [hp,getD_map_tr _ _ _ _ _ _ _ (Nat.le_refl _)]
    change branchCfg A.q (A.q+yes) (A.q+no) (endAt A F c t)=_
    rw [h.1]
  · intro j hj
    rw [hp,getD_map_tr _ _ _ _ _ _ _ (by omega),branch_live_id _ _ _ _ (h.2 j hj)]
    have hh:=h.2 j hj
    change ((tr A F c t).getD j c).state<A.q+B.q
    omega

/-- A literal comparator at ANY sufficiently big actual tape layout.
This preserves the precise miss configuration needed by subsequent stages. -/
theorem literal_run_at (key F : Bits) (T : Nat) (hk : key.length≤T) :
    Runs (literalComparator key) F (initial .decision (some (literalComparator key)) T)
      (literalTime key F)
      (Comparator.cfg key T (if key=F then (literalComparator key).q else (literalComparator key).q+1)
        (common key F) (common key F+1)) := by
  let n:=key.length
  let t:=rewindElapsed key F
  let C:=literalComparator key
  let B:=rewindCode key
  let c:=initial .decision (some C) T
  let P:=loadRowsAux key T 0 n
  let S:=rewindTrace key F T
  have hC : Legal .decision C := loader_legal key B (rewindCode_legal key)
  have hinit : c=loadingConfig key T 0 := initial_loading key B T (rewindCode_legal key)
  have hwhole : tr C F c (n+t)=P.take n ++ S.map (shiftConfig n) := by
    unfold tr
    have hload : makeChain (step .decision (some C) F) (loadingConfig key T 0) n=P := loading_chain key B F T 0 n (rewindCode_legal key) (by omega) hk
    rw [makeChain_splice,hinit,hload,
      loadRowsAux_getD key T 0 n n (Nat.le_refl _) _]
    simp only [Nat.zero_add]
    rw [continuation_start key T,literal_rewind_entry key T hk]
    exact congrArg (_ ++ ·) (continuation_chain key B F (Comparator.rewindCfg key T 0) T n t
      (rewindCode_legal key) (by
        rw [←literal_rewind_entry key T hk]
        exact loaded_start_inv key B F T hk))
  have hlP : P.length=n+1 := loadRowsAux_length _ _ _ _
  have htake : (P.take n).length=n := by simp [List.length_take,hlP]
  have hlS : S.length=t+1 := makeChain_length _ _ _
  have hleft (j:Nat) (hj:j<n) : (tr C F c (n+t)).getD j c=loadingConfig key T j := by
    rw [hwhole,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),List.getElem?_take]
    simp only [hj,if_pos]
    simpa only [P,Nat.zero_add,List.getD_eq_getElem?_getD] using
      loadRowsAux_getD key T 0 n j (by omega) c
  have hright (j:Nat) (hj:j≤t) :
      (tr C F c (n+t)).getD (n+j) c=shiftConfig n (S.getD j (Comparator.rewindCfg key T 0)) := by
    rw [hwhole,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),htake,Nat.add_sub_cancel_left]
    simp [List.getElem?_eq_getElem (by omega : j<S.length)]
  have hSlast : S.getD t (Comparator.rewindCfg key T 0)=
      shiftConfig n (Comparator.cfg key T (if key=F then 2 else 3)
        (common key F) (common key F+1)) := by
    change (rewindTrace key F T).getD (key.length+elapsed key F) _=_
    rw [rewindTrace_right key F T _ hk (Nat.le_refl _),cmpTrace_last key F T hk]
  constructor
  · change (tr C F c (n+t)).getD (n+t) c=_
    rw [hright t (Nat.le_refl _),hSlast]
    by_cases he:key=F <;> simp [n,shiftConfig,literalComparator,loader,rewindCode,code,Comparator.cfg,he,Nat.add_assoc]
  · intro j hj
    change ((tr C F c (n+t)).getD j c).state<C.q
    by_cases hpre:j<n
    · rw [hleft j hpre]
      change j<n+B.q
      omega
    · have hpost:j-n<t := by unfold literalTime at hj; dsimp [n,t] at *; omega
      rw [show j=n+(j-n) by omega,hright _ (by omega)]
      change n+(S.getD (j-n) (Comparator.rewindCfg key T 0)).state<n+B.q
      exact Nat.add_lt_add_left (rewindTrace_live key F T _ hk hpost) _

#print axioms run_exit
#print axioms literal_run_at
end ATG.PaperII.FiniteList

namespace ATG.PaperII.FiniteList
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove

/-- Blank origins of any legal physical code are identical. -/
theorem same_origin (A B : Code) (T : Nat) (ha : Legal .decision A) (hb : Legal .decision B) :
    initial .decision (some A) T=initial .decision (some B) T := by
  have nonempty (C : Code) (h : Legal .decision C) : C.rows.isEmpty=false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have h0 : C.rows.length=0 := by simpa using hh
    rw [h.2.1,decision_scans] at h0
    have hp:=h.1
    omega
  simp [initial,nonempty A ha,nonempty B hb]

theorem origin_as_cfg (A : Code) (T : Nat) (ha : Legal .decision A) :
    initial .decision (some A) T=Comparator.cfg [] T 0 0 0 := by
  have h := same_origin A code T ha code_legal
  rw [h]
  rfl

theorem inv_replace_state (C D : Code) (F : Bits) (T i s : Nat) (c : Config)
    (h : PaperI.Native.Inv .decision (some C) F T i c) (hs : s≤D.q+1) :
    PaperI.Native.Inv .decision (some D) F T i {c with state:=s} := by
  rcases h with ⟨_,h1,h2,h3,h4,h5,h6⟩
  exact ⟨hs,h1,h2,h3,h4,h5,h6⟩

theorem reset_run (key F : Bits) (T j : Nat) (hk : key.length≤T)
    (hj : j≤T) (hf : j≤F.length) :
    Runs resetCode F (Comparator.cfg key T 0 j (j+1)) (j+2) (Comparator.cfg key T 1 0 0) :=
  ⟨reset_last key F T j hk hj hf,fun i hi=>reset_live key F T j i hk hj hf hi⟩

theorem erase_start (key : Bits) (T : Nat) (hk : key.length≤T) :
    {Comparator.cfg key T 1 0 0 with state:=0}=initialCfg [] key T := by
  simp [initialCfg,KeyMove.cfg,Comparator.cfg,symbol_tab T key hk,
    symbol_tab T [] (Nat.zero_le _),blank_tab,tape]

theorem erase_end (A : Code) (T : Nat) (ha : Legal .decision A) :
    {finalCfg [] T with state:=0}=initial .decision (some A) T := by
  rw [origin_as_cfg A T ha]
  simp [finalCfg,KeyMove.cfg,Comparator.cfg,symbol_tab T [] (Nat.zero_le _),blank_tab,tape]

theorem erase_run (key F : Bits) (T : Nat) (hk : key.length≤T) :
    Runs moveCode F (initialCfg [] key T) (move_time [] key) (finalCfg [] T) := by
  have hK : K [] key≤T := by simp [K,hk]
  exact ⟨move_last [] key F T hK,fun j hj=>move_live [] key F T j hK hj⟩

/-- A miss is followed by reset, then erase, then a fresh origin run of D. -/
def eraseThen (D : Code) : Code := branchCode moveCode D 0 0
def cleanThen (D : Code) : Code := branchCode resetCode (eraseThen D) 0 0

theorem eraseThen_legal (D : Code) (hd : Legal .decision D) : Legal .decision (eraseThen D) :=
  branch_code_legal _ _ _ _ moveCode_legal hd hd.1 hd.1

theorem cleanThen_legal (D : Code) (hd : Legal .decision D) : Legal .decision (cleanThen D) :=
  branch_code_legal _ _ _ _ resetCode_legal (eraseThen_legal D hd)
    (eraseThen_legal D hd).1 (eraseThen_legal D hd).1

theorem eraseThen_run (D : Code) (key F : Bits) (T i u : Nat) (z : Config)
    (hd : Legal .decision D) (hk : key.length≤T)
    (hD : Runs D F (initial .decision (some D) T) u z) :
    Runs (eraseThen D) F (initialCfg [] key T) (move_time [] key+u) (shiftConfig moveCode.q z) := by
  have hi : PaperI.Native.Inv .decision (some moveCode) F T i (initialCfg [] key T) :=
    inv_mono (KeyMove.initial_inv [] key F T) (Nat.zero_le _)
  have hiD : PaperI.Native.Inv .decision (some D) F T (i+move_time [] key)
      {finalCfg [] T with state:=0} := by
    rw [erase_end D T hd]
    exact inv_mono (PaperI.Native.initial_inv .decision (some D) F T) (Nat.zero_le _)
  apply run_branch_then moveCode D F (initialCfg [] key T) (finalCfg [] T) z
    T i (move_time [] key) u 0 0 0 moveCode_legal hd hi (by unfold move_time; omega)
    (erase_run key F T hk) (Or.inl ⟨rfl,rfl⟩) _ hiD
  rw [erase_end D T hd]
  exact hD

theorem cleanThen_run (D : Code) (key F : Bits) (T i j u : Nat) (z : Config)
    (hd : Legal .decision D) (hk : key.length≤T)
    (hj : j≤T) (hf : j≤F.length)
    (hi : PaperI.Native.Inv .decision (some resetCode) F T i (Comparator.cfg key T 0 j (j+1)))
    (hD : Runs D F (initial .decision (some D) T) u z) :
    Runs (cleanThen D) F (Comparator.cfg key T 0 j (j+1))
      (j+2+(move_time [] key+u)) (shiftConfig resetCode.q (shiftConfig moveCode.q z)) := by
  have hiD : PaperI.Native.Inv .decision (some (eraseThen D)) F T (i+(j+2))
      {Comparator.cfg key T 1 0 0 with state:=0} := by
    rw [erase_start key T hk]
    exact inv_replace_state moveCode (eraseThen D) F T (i+(j+2)) 0 (initialCfg [] key T)
      (inv_mono (KeyMove.initial_inv [] key F T) (Nat.zero_le _)) (Nat.zero_le _)
  apply run_branch_then resetCode (eraseThen D) F (Comparator.cfg key T 0 j (j+1))
    (Comparator.cfg key T 1 0 0) (shiftConfig moveCode.q z)
    T i (j+2) (move_time [] key+u) 0 0 0 resetCode_legal (eraseThen_legal D hd) hi
    (by omega) (reset_run key F T j hk hj hf) (Or.inl ⟨rfl,rfl⟩) _ hiD
  rw [erase_start key T hk]
  exact eraseThen_run D key F T (i+(j+2)) u z hd hk hD

#print axioms same_origin
#print axioms origin_as_cfg
#print axioms inv_replace_state
#print axioms reset_run
#print axioms erase_start
#print axioms erase_end
#print axioms erase_run
#print axioms eraseThen_legal
#print axioms cleanThen_legal
#print axioms eraseThen_run
#print axioms cleanThen_run
end ATG.PaperII.FiniteList

namespace ATG.PaperII.FiniteList
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove

def terminalCode (b : Bool) : Code :=
  ⟨1,List.replicate 972 ⟨if b then 1 else 2,[0,0,0,0,0,1,1,1,1,1,1]⟩⟩

theorem terminalCode_legal (b : Bool) : Legal .decision (terminalCode b) := by
  refine ⟨by change 0<1; decide,by simp [terminalCode,decision_scans],?_⟩
  intro r hr
  have he : r=⟨if b then 1 else 2,[0,0,0,0,0,1,1,1,1,1,1]⟩ := (List.mem_replicate.mp hr).2
  subst r
  cases b <;> decide

theorem terminalCode_run (b : Bool) (F : Bits) (T : Nat) :
    ∃ z, Runs (terminalCode b) F (initial .decision (some (terminalCode b)) T) 1 z ∧
      z.state=(if b then (terminalCode b).q else (terminalCode b).q+1) := by
  let A:=terminalCode b
  let c:=initial .decision (some A) T
  have hc : c=Comparator.cfg [] T 0 0 0 := origin_as_cfg A T (terminalCode_legal b)
  have hr : actualRule .decision A F c=⟨if b then 1 else 2,[0,0,0,0,0,1,1,1,1,1,1]⟩ := by
    rw [hc]
    unfold actualRule
    rw [scanned_exact [] T 0 0 0 (Nat.zero_le _)]
    dsimp [Comparator.cfg,symbol,rowIndex,scanCode,inputSymbol,A,terminalCode]
    simp
  have hz : (step .decision (some A) F c).state=(if b then A.q else A.q+1) := by
    rw [step]
    have hh : c.state<A.q := by rw [hc]; change 0<1; decide
    simp only [hh,if_pos,hr,applyRow]
    cases b <;> rfl
  refine ⟨step .decision (some A) F c,⟨rfl,?_⟩,hz⟩
  intro j hj
  have he:j=0 := by omega
  subst j
  change c.state<A.q
  rw [hc]
  change 0<1
  decide

abbrev Entry := Bits × Bool

def stageCode (key : Bits) (hit : Bool) (D : Code) : Code :=
  branchCode (literalComparator key) (cleanThen D)
    (if hit then (cleanThen D).q else (cleanThen D).q+1) 0

theorem stageCode_legal (key : Bits) (hit : Bool) (D : Code)
    (hd : Legal .decision D) : Legal .decision (stageCode key hit D) := by
  apply branch_legal_wide _ _ _ _ (loader_legal _ _ (rewindCode_legal key)) (cleanThen_legal D hd)
  · split <;> omega
  · omega

/-- Compile a literal list of keys and specified branch outcomes, NOT a
precomputed list of unexecuted SAT decisions. The first matching key wins. -/
def listCode (default : Bool) : List Entry → Code
  | [] => terminalCode default
  | (key,hit)::rest => stageCode key hit (listCode default rest)

def lookup (default : Bool) (F : Bits) : List Entry→Bool
  | [] => default
  | (key,hit)::rest => if key=F then hit else lookup default F rest

def listTime (F : Bits) : List Entry→Nat
  | [] => 1
  | (key,_)::rest =>
    if key=F then literalTime key F
    else literalTime key F+(common key F+2+(move_time [] key+listTime F rest))

theorem list_legal (default : Bool) (es : List Entry) : Legal .decision (listCode default es) := by
  induction es with
  | nil => exact terminalCode_legal _
  | cons e es ih =>
    rcases e with ⟨key,hit⟩
    exact stageCode_legal key hit _ ih

theorem list_parse (default : Bool) (es : List Entry) :
    parseMarked .decision (markedCode .decision (listCode default es))=some (listCode default es) :=
  serialize_exact _ _ (list_legal default es)

theorem listTime_pos (F : Bits) (es : List Entry) : 0<listTime F es := by
  cases es with
  | nil => change 0<1; decide
  | cons e es =>
    rcases e with ⟨key,hit⟩
    unfold listTime
    unfold literalTime rewindElapsed elapsed
    split <;> omega

/-- Only keys visited before the first hit need tape capacity. -/
def need (F : Bits) : List Entry→Nat
  | [] => 0
  | (key,_)::rest => if key=F then key.length else max key.length (need F rest)

theorem need_le_time (F : Bits) (es : List Entry) : need F es≤listTime F es := by
  induction es with
  | nil => change 0≤1; decide
  | cons e es ih =>
    rcases e with ⟨key,b⟩
    by_cases he:key=F
    · rw [need,listTime,if_pos he,if_pos he]
      unfold literalTime rewindElapsed elapsed
      omega
    · rw [need,listTime,if_neg he,if_neg he]
      unfold literalTime rewindElapsed elapsed
      omega

theorem need_all (F : Bits) (es : List Entry) (T : Nat)
    (h : ∀ e∈es,e.1.length≤T) : need F es≤T := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rcases e with ⟨key,b⟩
    have hk : key.length≤T := h (key,b) (by simp)
    have ht:=ih (fun e hm=>h e (List.mem_cons_of_mem _ hm))
    by_cases he:key=F
    · exact (by simpa only [need,he,if_pos] using hk)
    · exact (by simpa only [need,he,if_neg] using Nat.max_le.mpr ⟨hk,ht⟩)

/-- Actual all-input native run, for an arbitrary supplied tape horizon
covering every literal key; ordered first match and default are exact. -/
theorem list_run_visited (default : Bool) (es : List Entry) (F : Bits) (T : Nat)
    (hT : need F es≤T) :
    ∃ z, Runs (listCode default es) F (initial .decision (some (listCode default es)) T)
      (listTime F es) z ∧
      z.state=(if lookup default F es then (listCode default es).q else (listCode default es).q+1) := by
  induction es with
  | nil => exact terminalCode_run default F T
  | cons e es ih =>
    rcases e with ⟨key,hit⟩
    let A:=literalComparator key
    let D:=listCode default es
    let B:=cleanThen D
    let C:=stageCode key hit D
    let a:=initial .decision (some A) T
    let t:=literalTime key F
    let j:=common key F
    let mid:=Comparator.cfg key T (if key=F then A.q else A.q+1) j (j+1)
    have hk : key.length≤T := by
      by_cases he:key=F
      · simpa only [need,he,if_pos] using hT
      · exact Nat.le_trans (Nat.le_max_left _ _) (by simpa only [need,he,if_neg] using hT)
    have hA : Legal .decision A := loader_legal _ _ (rewindCode_legal key)
    have hD : Legal .decision D := list_legal default es
    have hB : Legal .decision B := cleanThen_legal D hD
    have hC : Legal .decision C := stageCode_legal key hit D hD
    have hinit : initial .decision (some C) T=a := same_origin C A T hC hA
    have hrun : Runs A F a t mid := literal_run_at key F T hk
    have ht : 0<t := by dsimp [t,literalTime,rewindElapsed,elapsed]; omega
    have hAi := PaperI.Native.initial_inv .decision (some A) F T
    by_cases he:key=F
    · let y:=if hit then B.q else B.q+1
      have hr := run_exit A B F a mid T 0 t y 0 hA hAi ht hrun
      refine ⟨branchCfg A.q (A.q+y) (A.q+0) mid,?_,?_⟩
      · change Runs C F (initial .decision (some C) T) (listTime F ((key,hit)::es)) _
        rw [hinit,listTime,if_pos he]
        exact hr
      · change (branchCfg A.q (A.q+y) (A.q+0) mid).state =
          (if lookup default F ((key,hit)::es) then C.q else C.q+1)
        rw [lookup,if_pos he]
        change (branchCfg A.q (A.q+y) (A.q+0) mid).state =
          (if hit then A.q+B.q else A.q+B.q+1)
        cases hit <;> simp [branchCfg,branchDest,mid,Comparator.cfg,he,y,Nat.add_assoc]
    · have htail : need F es≤T := Nat.le_trans (Nat.le_max_right _ _) (by simpa only [need,he,if_neg] using hT)
      obtain ⟨z,hr,hz⟩ := ih htail
      have hh := common_bounds key F
      have hiR : PaperI.Native.Inv .decision (some resetCode) F T t (Comparator.cfg key T 0 j (j+1)) := by
        have hv := run_inv A F a mid T 0 t hA hAi hrun
        exact inv_replace_state A resetCode F T t 0 mid (by simpa only [Nat.zero_add] using hv) (Nat.zero_le _)
      have hclean := cleanThen_run D key F T t j (listTime F es) z hD hk
        (by dsimp [j]; omega) hh.2 hiR hr
      have hmid : {mid with state:=0}=Comparator.cfg key T 0 j (j+1) := rfl
      have hiB : PaperI.Native.Inv .decision (some B) F T (0+t) {mid with state:=0} :=
        inv_replace_state A B F T (0+t) 0 mid (run_inv A F a mid T 0 t hA hAi hrun) (Nat.zero_le _)
      let y:=if hit then B.q else B.q+1
      have hmiss : mid.state=A.q+1 ∧ (0:Nat)=0 := by simp [mid,Comparator.cfg,he]
      have hnext : Runs B F {mid with state:=0}
          (j+2+(move_time [] key+listTime F es))
          (shiftConfig resetCode.q (shiftConfig moveCode.q z)) := hclean
      have htotal := run_branch_then A B F a mid _ T 0 t _ y 0 0 hA hB hAi ht hrun
        (Or.inr hmiss) hnext hiB
      refine ⟨shiftConfig A.q (shiftConfig resetCode.q (shiftConfig moveCode.q z)),?_,?_⟩
      · change Runs C F (initial .decision (some C) T) (listTime F ((key,hit)::es)) _
        rw [hinit,listTime,if_neg he]
        exact htotal
      · change (shiftConfig A.q (shiftConfig resetCode.q (shiftConfig moveCode.q z))).state =
          (if lookup default F ((key,hit)::es) then C.q else C.q+1)
        rw [lookup,if_neg he]
        change A.q+(resetCode.q+(moveCode.q+z.state)) =
          (if lookup default F es then A.q+B.q else A.q+B.q+1)
        have hz' : z.state=(if lookup default F es then D.q else D.q+1):=hz
        have hBq : B.q=resetCode.q+(moveCode.q+D.q) := rfl
        rw [hz',hBq]
        split <;> omega

#print axioms terminalCode_legal
#print axioms terminalCode_run
#print axioms stageCode_legal
#print axioms list_legal
#print axioms list_parse
#print axioms listTime_pos
#print axioms need_le_time
#print axioms need_all
#print axioms list_run_visited
end ATG.PaperII.FiniteList

namespace ATG.PaperII.FiniteList
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator ATG.PaperII.KeyMove

theorem list_run (default : Bool) (es : List Entry) (F : Bits) (T : Nat)
    (hT : ∀ e∈es,e.1.length≤T) :
    ∃ z, Runs (listCode default es) F (initial .decision (some (listCode default es)) T)
      (listTime F es) z ∧
      z.state=(if lookup default F es then (listCode default es).q else (listCode default es).q+1) :=
  list_run_visited default es F T (need_all F es T hT)

def sizeBudget : List Entry→Nat
  | [] => 1
  | (key,_)::es => 2*key.length+6+sizeBudget es
def timeBudget : List Entry→Nat
  | [] => 1
  | (key,_)::es => 6*key.length+7+timeBudget es

theorem list_states (default : Bool) (es : List Entry) : (listCode default es).q=sizeBudget es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨key,hit⟩
    simp [listCode,stageCode,cleanThen,eraseThen,branchCode,resetCode,moveCode,
      literalComparator,loader,rewindCode,code,sizeBudget,ih]
    omega

theorem list_code_size (default : Bool) (es : List Entry) :
    (markedCode .decision (listCode default es)).length ≤
      sizeBudget es+2+972*sizeBudget es*(sizeBudget es+24) := by
  rw [serialize_length _ _ (list_legal default es),list_states default es,decision_scans]
  have hw : width (sizeBudget es)≤sizeBudget es+2 := by
    have := Nat.log2_le_self (sizeBudget es+1)
    unfold width; omega
  rw [rowWidth]
  simp only [fields]
  have hmul:=Nat.mul_le_mul_left (972*sizeBudget es) (show width (sizeBudget es)+22≤sizeBudget es+24 by omega)
  rw [Nat.mul_comm (sizeBudget es) 972]
  change sizeBudget es+2+(972*sizeBudget es)*(width (sizeBudget es)+22) ≤ _
  exact Nat.add_le_add_left hmul _

theorem list_elapsed_budget (F : Bits) (es : List Entry) : listTime F es≤timeBudget es := by
  induction es with
  | nil => change 1≤1; decide
  | cons e es ih =>
    rcases e with ⟨key,b⟩
    have hl:=literalComparator_elapsed key F
    have hj:=(common_bounds key F).1
    by_cases he:key=F
    · rw [listTime,timeBudget,if_pos he]
      unfold literalTime rewindElapsed elapsed
      omega
    · rw [listTime,timeBudget,if_neg he]
      unfold move_time K literalTime rewindElapsed elapsed
      simp
      omega

def listDegree (es : List Entry) : Nat := timeBudget es+1

theorem list_clock (F : Bits) (es : List Entry) :
    listTime F es≤(F.length+2)^listDegree es := by
  have h:=list_elapsed_budget F es
  have hp:=pow_linear_bound (F.length+2) (timeBudget es) (by omega)
  unfold listDegree
  omega

/-- Actual all-input conventional terminality for the finite literal decision
list, at its genuine elapsed time and ordinary degree. -/
theorem list_terminal (default : Bool) (es : List Entry) (F : Bits) :
    ∃ Z z W vals,
      Term (listCode default es) F (listDegree es) (listTime F es) Z vals ∧
      checkPackedTrace .decision (markedCode .decision (listCode default es))
        (mark F) (listTime F es) z=true ∧
      checkPackedClock (F.length+2) (listTime F es) (listDegree es) W=true ∧
      (Z.getD (listTime F es) (initial .decision (some (listCode default es)) (listTime F es))).state=
        if lookup default F es then (listCode default es).q else (listCode default es).q+1 := by
  let t:=listTime F es
  let C:=listCode default es
  let c:=initial .decision (some C) t
  let Z:=tr C F c t
  obtain ⟨z,hz,hv⟩:=list_run_visited default es F t (need_le_time F es)
  have hcheck : checkRows .decision (some C) F t Z=true :=
    (checkRows_exact _ _ _ _ _).mpr
      ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have hpack:=checked_packed_roundtrip_valid (list_parse default es) hcheck
  have hlast : (Z.getD t c).state=if lookup default F es then C.q else C.q+1 := by
    change (endAt C F c t).state=_
    rw [hz.1]
    exact hv
  have hfirst : firstTerminalRows .decision C F t Z :=
    ⟨(checkRows_exact _ _ _ _ _).mp hcheck,listTime_pos F es,hz.2,
      by rw [hlast]; by_cases he:lookup default F es=true <;> simp [he]⟩
  have hc:=list_clock F es
  obtain ⟨vals,hterm⟩:=(term_clock_exact C F (listDegree es) t Z).mpr
    ⟨by unfold listDegree; omega,hfirst,hc⟩
  obtain ⟨W,hW⟩:=packedClock_exists (by omega) (listTime_pos F es) hc
  exact ⟨Z,_,W,vals,hterm,hpack,hW,hlast⟩

#print axioms list_run
#print axioms list_states
#print axioms list_code_size
#print axioms list_elapsed_budget
#print axioms list_clock
#print axioms list_terminal
end ATG.PaperII.FiniteList
