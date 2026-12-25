import PaperIIComparator

/-! Actual native data transfer. A contiguous generated trit key on work
tape 1 is moved to work tape 0, stale destination suffix is erased, and
all three moving heads return to their true origins. Scratch tape 2 has
one temporary origin marker and is cleared on completion. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.KeyMove
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator

abbrev Bits := PaperI.Native.Bits

def acts (d s m mv : Nat) : List Nat :=
  [d,s,m,0,0,1,mv,mv,mv,1,1]

def moveRow (q d s m : Nat) : Row :=
  if q=0 then ⟨1,acts d s 1 1⟩
  else if q=1 then
    if d=0 ∧ s=0 then ⟨2,acts 0 0 m 1⟩
    else ⟨1,acts s 0 m 2⟩
  else if m=1 then ⟨3,acts d s 0 1⟩
  else ⟨2,acts d s m 0⟩

def moveCode : Code :=
  ⟨3,(List.range (3*972)).map (fun j =>
    moveRow (j/972) ((j%243)/81) ((j%81)/27) ((j%27)/9))⟩

theorem moveRow_legal (q d s m : Nat) (hd : d<3) (hs : s<3) (hm : m<3) :
    rowOK .decision 3 (moveRow q d s m)=true := by
  unfold moveRow
  repeat' first | split | apply (rowOK_iff _ _ _).mpr
  all_goals simp [acts,fields] <;> omega

theorem moveCode_legal : Legal .decision moveCode := by
  refine ⟨by decide,by simp [moveCode,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  apply moveRow_legal
  · have := Nat.mod_lt j (by decide : 0<243); omega
  · have := Nat.mod_lt j (by decide : 0<81); omega
  · have := Nat.mod_lt j (by decide : 0<27); omega

theorem moveCode_parse : parseMarked .decision (markedCode .decision moveCode)=some moveCode :=
  serialize_exact _ _ moveCode_legal

/-- Explicit finite tape cell arrays, not unrepresented memory addresses. -/
def tab (T : Nat) (f : Nat→Nat) : List Nat := (List.range (T+1)).map f

theorem tab_length (T : Nat) (f : Nat→Nat) : (tab T f).length=T+1 := by simp [tab]

theorem tab_get (T : Nat) (f : Nat→Nat) (i : Nat) (hi : i≤T) :
    (tab T f).getD i 0=f i := by
  simp [tab,List.getD_eq_getElem?_getD,show i<T+1 by omega]

theorem tab_set (T : Nat) (f : Nat→Nat) (i v : Nat) (hi : i≤T) :
    (tab T f).set i v=tab T (fun j => if j=i then v else f j) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j≤T
  · by_cases he : j=i
    · subst j
      simp [tab,show i<T+1 by omega]
    · simp [tab,he,Ne.symm he,show j<T+1 by omega]
  · by_cases he : j=i <;> simp_all [tab,show ¬j<T+1 by omega]

theorem tab_same (T : Nat) (f : Nat→Nat) (i : Nat) (hi : i≤T) :
    (tab T f).set i (f i)=tab T f := by
  rw [tab_set T f i (f i) hi]
  congr 1
  funext j
  split
  · rename_i h; rw [h]
  · rfl

theorem blank_tab (T : Nat) : tab T (fun _=>0)=List.replicate (T+1) 0 := by
  simp [tab,List.map_const']

theorem symbol_some (key : Bits) (i : Nat) (hi : i<key.length) : symbol key i ≠ 0 := by
  simp [symbol,List.getElem?_eq_getElem hi,trit]

theorem symbol_none (key : Bits) (i : Nat) (hi : key.length≤i) : symbol key i=0 := by
  simp [symbol,List.getElem?_eq_none hi]

theorem symbol_tab (T : Nat) (key : Bits) (hk : key.length≤T) :
    tab T (symbol key)=tape key T := by
  apply List.ext_getElem?
  intro j
  have hlen := tape_length key T hk
  by_cases hj : j≤T
  · have h := tape_getD key T j hk
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : j<(tape key T).length)] at h
    simp [tab,show j<T+1 by omega,List.getElem?_eq_getElem (by omega : j<(tape key T).length)]
    exact h.symm
  · simp [tab,show ¬j<T+1 by omega,List.getElem?_eq_none (by omega : (tape key T).length≤j)]

/-- Before and after each processed cell, the destination/source arrays
have literal, pointwise equations. -/
def destAt (key old : Bits) (k j : Nat) : Nat := if j<k then symbol key j else symbol old j
def srcAt (key : Bits) (k j : Nat) : Nat := if j<k then 0 else symbol key j
def marker (j : Nat) : Nat := if j=0 then 1 else 0

def cfg (T q head : Nat) (d s m : Nat→Nat) : Config :=
  ⟨q,0,[head,head,head,0,0],
    [tab T d,tab T s,tab T m,List.replicate (T+1) 0,List.replicate (T+1) 0],[]⟩

theorem scanned (T q i : Nat) (d s m : Nat→Nat) (hi : i≤T) :
    scannedWork .decision (cfg T q i d s m)=[d i,s i,m i,0,0] := by
  have hd:=tab_get T d i hi
  have hs:=tab_get T s i hi
  have hm:=tab_get T m i hi
  simp only [List.getD_eq_getElem?_getD] at hd hs hm
  simp [cfg,scannedWork,tapes,List.range_succ,List.replicate_succ,hd,hs,hm]

theorem actual_rule (T q i : Nat) (d s m : Nat→Nat)
    (hi : i≤T) (hq : q<3) (hd : d i<3) (hs : s i<3) (hm : m i<3) (F : Bits) :
    actualRule .decision moveCode F (cfg T q i d s m)=moveRow q (d i) (s i) (m i) := by
  have hj : rowIndex .decision (cfg T q i d s m).state
      (inputSymbol F (cfg T q i d s m).inputHead)
      (scannedWork .decision (cfg T q i d s m)) =
      q*972+d i*81+s i*27+m i*9 := by
    rw [scanned T q i d s m hi]
    simp [cfg,rowIndex,scanCode,inputSymbol,decision_scans]
    omega
  let j:=q*972+d i*81+s i*27+m i*9
  have hJ : j<3*972 := by dsimp [j]; omega
  have hQ : j/972=q := by dsimp [j]; omega
  have hD : j%243/81=d i := by dsimp [j]; omega
  have hS : j%81/27=s i := by dsimp [j]; omega
  have hM : j%27/9=m i := by dsimp [j]; omega
  unfold actualRule moveCode
  rw [hj]
  change ((List.range (3*972)).map (fun j => moveRow (j/972) ((j%243)/81) ((j%81)/27) ((j%27)/9))).getD j _=_
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hJ,
    Option.map_some,Option.getD_some,hQ,hD,hS,hM]

theorem apply_move (T q i dest vd vs vm mv : Nat) (d s m : Nat→Nat)
    (hi : i≤T) (F : Bits) :
    applyRow .decision F (cfg T q i d s m) ⟨dest,acts vd vs vm mv⟩ =
      cfg T dest (moveHead i mv)
        (fun j=>if j=i then vd else d j)
        (fun j=>if j=i then vs else s j)
        (fun j=>if j=i then vm else m j) := by
  simp [cfg,applyRow,acts,tapes,moveInput,moveHead,appendAction,List.range_succ,
    List.replicate_succ,tab_set T d i vd hi,tab_set T s i vs hi,tab_set T m i vm hi]

theorem update_same (f : Nat→Nat) (i : Nat) : (fun j=>if j=i then f i else f j)=f := by
  funext j
  split
  · rename_i h; rw [h]
  · rfl

def initialCfg (key old : Bits) (T : Nat) : Config :=
  cfg T 0 0 (symbol old) (symbol key) (fun _=>0)

def forwardCfg (key old : Bits) (T i : Nat) : Config :=
  cfg T 1 i (destAt key old i) (srcAt key i) marker

def rewindCfg (key : Bits) (T i : Nat) : Config :=
  cfg T 2 i (symbol key) (fun _=>0) marker

def finalCfg (key : Bits) (T : Nat) : Config :=
  cfg T 3 0 (symbol key) (fun _=>0) (fun _=>0)

theorem initial_step (key old F : Bits) (T : Nat) :
    step .decision (some moveCode) F (initialCfg key old T)=forwardCfg key old T 0 := by
  unfold initialCfg
  rw [step]
  change (if 0<3 then applyRow .decision F (cfg T 0 0 (symbol old) (symbol key) (fun _=>0))
    (actualRule .decision moveCode F (cfg T 0 0 (symbol old) (symbol key) (fun _=>0))) else _) = _
  rw [if_pos (by decide),actual_rule T 0 0 _ _ _ (Nat.zero_le _) (by decide)
    (symbol_lt old 0) (symbol_lt key 0) (by decide)]
  change applyRow .decision F (cfg T 0 0 (symbol old) (symbol key) (fun _=>0))
    ⟨1,acts (symbol old 0) (symbol key 0) 1 1⟩=_
  rw [apply_move _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) F,update_same,update_same]
  rfl

theorem destAt_next (key old : Bits) (i : Nat) :
    (fun j=>if j=i then symbol key i else destAt key old i j)=destAt key old (i+1) := by
  funext j
  unfold destAt
  by_cases he : j=i
  · simp [he]
  · simp only [he,if_false]
    by_cases hj : j<i <;> simp [hj,show (j<i+1) = (j<i) by apply propext; omega]

theorem srcAt_next (key : Bits) (i : Nat) :
    (fun j=>if j=i then 0 else srcAt key i j)=srcAt key (i+1) := by
  funext j
  unfold srcAt
  by_cases he : j=i
  · simp [he]
  · simp only [he,if_false]
    by_cases hj : j<i <;> simp [hj,show (j<i+1) = (j<i) by apply propext; omega]

def K (key old : Bits) := max key.length old.length

/-- A genuine forward transition: one physical source symbol is moved,
one stale destination cell overwritten, both heads advance. -/
theorem forward_step (key old F : Bits) (T i : Nat) (hT : K key old≤T) (hi : i<K key old) :
    step .decision (some moveCode) F (forwardCfg key old T i)=forwardCfg key old T (i+1) := by
  have hne : ¬(symbol old i=0 ∧ symbol key i=0) := by
    intro h
    have ho : i<old.length ∨ i<key.length := by unfold K at hi; omega
    rcases ho with ho|hk
    · exact symbol_some old i ho h.1
    · exact symbol_some key i hk h.2
  have hd : destAt key old i i=symbol old i := by simp [destAt]
  have hs : srcAt key i i=symbol key i := by simp [srcAt]
  have hm : marker i<3 := by unfold marker; split <;> decide
  unfold forwardCfg
  rw [step]
  change (if 1<3 then applyRow .decision F (cfg T 1 i (destAt key old i) (srcAt key i) marker)
    (actualRule .decision moveCode F (cfg T 1 i (destAt key old i) (srcAt key i) marker)) else _) = _
  rw [if_pos (by decide),actual_rule T 1 i _ _ _ (by omega) (by decide)
    (by rw [hd]; exact symbol_lt old i)
    (by rw [hs]; exact symbol_lt key i) hm]
  simp [hd,hs,moveRow,hne]
  rw [apply_move _ _ _ _ _ _ _ _ _ _ _ (by omega) F,destAt_next,srcAt_next,update_same]
  rfl

theorem final_dest (key old : Bits) : destAt key old (K key old)=symbol key := by
  funext j
  unfold destAt
  split
  · rfl
  · rename_i hj
    have h1 : old.length≤j := by unfold K at hj; omega
    have h2 : key.length≤j := by unfold K at hj; omega
    rw [symbol_none old j h1,symbol_none key j h2]

theorem final_src (key old : Bits) : srcAt key (K key old)=(fun _=>0) := by
  funext j
  unfold srcAt
  split
  · rfl
  · rename_i hj
    exact symbol_none key j (by unfold K at hj; omega)

#print axioms moveRow_legal
#print axioms moveCode_legal
#print axioms moveCode_parse
#print axioms tab_length
#print axioms tab_get
#print axioms tab_set
#print axioms tab_same
#print axioms blank_tab
#print axioms symbol_some
#print axioms symbol_none
#print axioms symbol_tab
#print axioms scanned
#print axioms actual_rule
#print axioms apply_move
#print axioms update_same
#print axioms initial_step
#print axioms destAt_next
#print axioms srcAt_next
#print axioms forward_step
#print axioms final_dest
#print axioms final_src
end ATG.PaperII.KeyMove

namespace ATG.PaperII.KeyMove
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator

theorem to_rewind (key old F : Bits) (T : Nat) (hT : K key old≤T) :
    step .decision (some moveCode) F (forwardCfg key old T (K key old)) =
      rewindCfg key T (K key old) := by
  let k:=K key old
  have hk : k≤T := hT
  have hd : symbol key k=0 := symbol_none key k (by dsimp [k,K]; omega)
  have hm : marker k<3 := by unfold marker; split <;> decide
  unfold forwardCfg
  rw [final_dest,final_src,step]
  change (if 1<3 then applyRow .decision F (cfg T 1 k (symbol key) (fun _=>0) marker)
    (actualRule .decision moveCode F (cfg T 1 k (symbol key) (fun _=>0) marker)) else _) = _
  rw [if_pos (by decide),actual_rule T 1 k _ _ _ hk (by decide) (symbol_lt key k) (by decide) hm]
  change applyRow .decision F (cfg T 1 k (symbol key) (fun _=>0) marker)
    (moveRow 1 (symbol key k) 0 (marker k))=_
  have hr : moveRow 1 (symbol key k) 0 (marker k)=⟨2,acts (symbol key k) 0 (marker k) 1⟩ := by simp [moveRow,hd]
  rw [hr,apply_move _ _ _ _ _ _ _ _ _ _ _ hk F,update_same,update_same]
  simp only [ite_self]
  simp [rewindCfg,moveHead,k]

theorem rewind_step (key F : Bits) (T i : Nat) (hi : i≤T) (hp : 0<i) :
    step .decision (some moveCode) F (rewindCfg key T i)=rewindCfg key T (i-1) := by
  unfold rewindCfg
  rw [step]
  change (if 2<3 then applyRow .decision F (cfg T 2 i (symbol key) (fun _=>0) marker)
    (actualRule .decision moveCode F (cfg T 2 i (symbol key) (fun _=>0) marker)) else _) = _
  rw [if_pos (by decide),actual_rule T 2 i _ _ _ hi (by decide) (symbol_lt key i) (by decide)
    (by simp [marker,show i≠0 by omega])]
  have hr : moveRow 2 (symbol key i) 0 (marker i)=⟨2,acts (symbol key i) 0 (marker i) 0⟩ := by
    simp [moveRow,marker,show i≠0 by omega]
  rw [hr,apply_move _ _ _ _ _ _ _ _ _ _ _ hi F,update_same,update_same]
  simp only [ite_self]
  rfl

theorem marker_clear : (fun j=>if j=0 then 0 else marker j)=(fun _=>0) := by
  funext j
  by_cases hj : j=0 <;> simp [marker,hj]

theorem final_step (key F : Bits) (T : Nat) :
    step .decision (some moveCode) F (rewindCfg key T 0)=finalCfg key T := by
  unfold rewindCfg
  rw [step]
  change (if 2<3 then applyRow .decision F (cfg T 2 0 (symbol key) (fun _=>0) marker)
    (actualRule .decision moveCode F (cfg T 2 0 (symbol key) (fun _=>0) marker)) else _) = _
  rw [if_pos (by decide),actual_rule T 2 0 _ _ _ (Nat.zero_le _) (by decide) (symbol_lt key 0)
    (by decide) (by decide)]
  change applyRow .decision F (cfg T 2 0 (symbol key) (fun _=>0) marker)
    ⟨3,acts (symbol key 0) 0 0 1⟩=_
  rw [apply_move _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) F,update_same,marker_clear]
  simp only [ite_self]
  rfl

def forwardRows (key old : Bits) (T i : Nat) : Nat→List Config
  | 0 => [forwardCfg key old T i]
  | n+1 => forwardCfg key old T i :: forwardRows key old T (i+1) n
def backRows (key : Bits) (T i : Nat) : Nat→List Config
  | 0 => [rewindCfg key T i]
  | n+1 => rewindCfg key T i :: backRows key T (i-1) n

theorem forward_chain (key old F : Bits) (T i n : Nat)
    (hT : K key old≤T) (h : i+n≤K key old) :
    makeChain (step .decision (some moveCode) F) (forwardCfg key old T i) n =
      forwardRows key old T i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,forward_step key old F T i hT (by omega),forwardRows,ih (i+1) (by omega)]

theorem back_chain (key F : Bits) (T i n : Nat) (hi : i≤T) (hn : n≤i) :
    makeChain (step .decision (some moveCode) F) (rewindCfg key T i) n =
      backRows key T i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,rewind_step key F T i hi (by omega),backRows,ih (i-1) (by omega) (by omega)]

theorem forward_getD (key old : Bits) (T i n j : Nat) (hj : j≤n) (d : Config) :
    (forwardRows key old T i n).getD j d=forwardCfg key old T (i+j) := by
  induction n generalizing i j with
  | zero =>
    have he : j=0 := by omega
    subst j; simp [forwardRows]
  | succ n ih =>
    cases j with
    | zero => simp [forwardRows]
    | succ j =>
      simpa [forwardRows,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (i+1) j (by omega)

theorem back_getD (key : Bits) (T i n j : Nat) (hj : j≤n) (d : Config) :
    (backRows key T i n).getD j d=rewindCfg key T (i-j) := by
  induction n generalizing i j with
  | zero =>
    have he : j=0 := by omega
    subst j; simp [backRows]
  | succ n ih =>
    cases j with
    | zero => simp [backRows]
    | succ j =>
      have h:=ih (i-1) j (by omega)
      simpa [backRows,show i-1-j=i-(j+1) by omega] using h

/-- Actual prefix at any forward step after the initialization transition. -/
theorem forward_prefix (key old F : Bits) (T j : Nat)
    (hT : K key old≤T) (hj : j≤K key old) :
    (makeChain (step .decision (some moveCode) F) (initialCfg key old T) (j+1)).getD
      (j+1) (initialCfg key old T)=forwardCfg key old T j := by
  rw [makeChain,initial_step key old F T,forward_chain key old F T 0 j hT (by omega)]
  change (forwardRows key old T 0 j).getD j _=_
  rw [forward_getD key old T 0 j j (Nat.le_refl _)]
  simp

def move_time (key old : Bits) : Nat := 2*K key old+3

theorem transition_to_rewind (key old F : Bits) (T : Nat) (hT : K key old≤T) :
    (makeChain (step .decision (some moveCode) F) (initialCfg key old T) (K key old+2)).getD
      (K key old+2) (initialCfg key old T)=rewindCfg key T (K key old) := by
  rw [show K key old+2=K key old+1+1 by omega,makeChain_splice,
    forward_prefix key old F T (K key old) hT (Nat.le_refl _)]
  have hL : ((makeChain (step .decision (some moveCode) F) (initialCfg key old T)
      (K key old+1)).take (K key old+1)).length=K key old+1 := by
    simp [List.length_take,makeChain_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hL,Nat.add_sub_cancel_left]
  simp [makeChain,to_rewind key old F T hT]

/-- Exact rewind row at its actual elapsed position in the whole move. -/
theorem rewind_prefix (key old F : Bits) (T j : Nat)
    (hT : K key old≤T) (hj : j≤K key old) :
    (makeChain (step .decision (some moveCode) F) (initialCfg key old T) (K key old+2+j)).getD
      (K key old+2+j) (initialCfg key old T)=rewindCfg key T (K key old-j) := by
  rw [makeChain_splice,transition_to_rewind key old F T hT,
    back_chain key F T (K key old) j hT hj]
  have hL : ((makeChain (step .decision (some moveCode) F) (initialCfg key old T)
      (K key old+2)).take (K key old+2)).length=K key old+2 := by
    simp [List.length_take,makeChain_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hL,Nat.add_sub_cancel_left]
  simpa only [List.getD_eq_getElem?_getD] using
    back_getD key T (K key old) j j (Nat.le_refl _) (initialCfg key old T)

def trace (key old F : Bits) (T : Nat) : List Config :=
  makeChain (step .decision (some moveCode) F) (initialCfg key old T) (move_time key old)

/-- Complete actual first-exit state at exactly 2*max(lengths)+3. -/
theorem move_last (key old F : Bits) (T : Nat) (hT : K key old≤T) :
    (trace key old F T).getD (move_time key old) (initialCfg key old T)=finalCfg key T := by
  have h:=rewind_prefix key old F T (K key old) hT (Nat.le_refl _)
  rw [Nat.sub_self] at h
  unfold trace move_time
  rw [show 2*K key old+3=K key old+2+K key old+1 by omega,makeChain_splice,h]
  have hL : ((makeChain (step .decision (some moveCode) F) (initialCfg key old T)
      (K key old+2+K key old)).take (K key old+2+K key old)).length=K key old+2+K key old := by
    simp [List.length_take,makeChain_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hL,Nat.add_sub_cancel_left]
  simp [makeChain,final_step key F T]

theorem move_live (key old F : Bits) (T j : Nat) (hT : K key old≤T) (hj : j<move_time key old) :
    ((trace key old F T).getD j (initialCfg key old T)).state<moveCode.q := by
  unfold trace
  rw [makeChain_getD_at _ _ _ _ _ (by omega)]
  by_cases hzero : j=0
  · subst j
    change 0<3
    decide
  · by_cases hf : j≤K key old+1
    · have he : j=j-1+1 := by omega
      rw [he,forward_prefix key old F T (j-1) hT (by omega)]
      change 1<3
      decide
    · have he : j=K key old+2+(j-(K key old+2)) := by omega
      have ht : j-(K key old+2)≤K key old := by unfold move_time at hj; omega
      rw [he,rewind_prefix key old F T _ hT ht]
      change 2<3
      decide

/-- Physical data-placement correctness: the output is genuinely in the
same head-zero tape layout expected by the fixed native comparator. -/
theorem move_places_key (key old F : Bits) (T : Nat) (hT : K key old≤T) :
    (trace key old F T).getD (move_time key old) (initialCfg key old T)=
      Comparator.cfg key T 3 0 0 := by
  rw [move_last key old F T hT]
  simp [finalCfg,cfg,Comparator.cfg,symbol_tab T key (by unfold K at hT; omega),blank_tab]

#print axioms to_rewind
#print axioms rewind_step
#print axioms marker_clear
#print axioms final_step
#print axioms forward_chain
#print axioms back_chain
#print axioms forward_getD
#print axioms back_getD
#print axioms forward_prefix
#print axioms transition_to_rewind
#print axioms rewind_prefix
#print axioms move_last
#print axioms move_live
#print axioms move_places_key
end ATG.PaperII.KeyMove

namespace ATG.PaperII.KeyMove
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator

/-- The actual generated-key preloaded start configuration satisfies
the native finite tape invariant. -/
theorem initial_inv (key old F : Bits) (T : Nat) :
    PaperI.Native.Inv .decision (some moveCode) F T 0 (initialCfg key old T) := by
  unfold PaperI.Native.Inv
  refine ⟨by change 0≤4; decide,by simp [initialCfg,cfg],rfl,?_,rfl,?_,by simp [initialCfg,cfg]⟩
  · simp [initialCfg,cfg]
  · intro xs hx
    simp [initialCfg,cfg] at hx
    have hsym (key : Bits) :
        (tab T (symbol key)).length=T+1 ∧ ∀ a∈tab T (symbol key), a<3 := by
      refine ⟨tab_length _ _,?_⟩
      intro a ha
      rcases List.mem_map.mp ha with ⟨j,_,rfl⟩
      exact symbol_lt key j
    rcases hx with rfl | rfl | rfl | rfl
    · exact hsym old
    · exact hsym key
    · simp [blank_tab]
    · simp [List.mem_replicate]

/-- Exact shifted continuation row after a branch prefix, even when the
prefix terminal destinations have been redirected to live states. -/
theorem branch_suffix_row (C D : Code) (yes no j : Nat) (hc : Legal .decision C)
    (hj : j<D.rows.length) :
    (branchCode C D yes no).rows.getD (C.q*scans .decision+j) (defaultRow (branchCode C D yes no).q)=
      shiftRow C.q (D.rows.getD j (defaultRow D.q)) := by
  unfold branchCode
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [hc.2.1]),List.length_map,hc.2.1,
    Nat.add_sub_cancel_left]
  simp [List.getElem?_eq_getElem hj]

theorem branch_suffix_rule (C D : Code) (F : Bits) (c : Config) (yes no : Nat)
    (hc : Legal .decision C) (hd : Legal .decision D) (hs : c.state<D.q)
    (hw : ∀ a∈scannedWork .decision c,a<3) :
    actualRule .decision (branchCode C D yes no) F (shiftConfig C.q c)=
      shiftRow C.q (actualRule .decision D F c) := by
  let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hj : j<D.rows.length := by
    rw [hd.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hr : rowIndex .decision (shiftConfig C.q c).state
      (inputSymbol F (shiftConfig C.q c).inputHead)
      (scannedWork .decision (shiftConfig C.q c))=C.q*scans .decision+j := by
    simp [shiftConfig,scannedWork,rowIndex,j,Nat.add_mul,Nat.add_assoc]
  unfold actualRule
  rw [hr,branch_suffix_row C D yes no j hc hj]

theorem branch_suffix_step (C D : Code) (F : Bits) (c : Config) (yes no : Nat)
    (hc : Legal .decision C) (hd : Legal .decision D)
    (hw : ∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (branchCode C D yes no)) F (shiftConfig C.q c)=
      shiftConfig C.q (step .decision (some D) F c) := by
  by_cases hs : c.state<D.q
  · have hs' : (shiftConfig C.q c).state<(branchCode C D yes no).q := by
      simp [shiftConfig,branchCode,hs]
    simp only [step,hs,hs',if_pos]
    rw [branch_suffix_rule C D F c yes no hc hd hs hw]
    rfl
  · have hs' : (branchCode C D yes no).q≤(shiftConfig C.q c).state := by
      simp [shiftConfig,branchCode]; omega
    rw [terminal_frozen hs',terminal_frozen (Nat.le_of_not_gt hs)]

theorem branch_suffix_chain (C D : Code) (F : Bits) (c : Config) (yes no T i n : Nat)
    (hc : Legal .decision C) (hd : Legal .decision D)
    (hi : PaperI.Native.Inv .decision (some D) F T i c) :
    makeChain (step .decision (some (branchCode C D yes no)) F) (shiftConfig C.q c) n =
      (makeChain (step .decision (some D) F) c n).map (shiftConfig C.q) := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,makeChain,List.map_cons,branch_suffix_step C D F c yes no hc hd (inv_scanned hi)]
    rw [ih _ (i+1) (inv_step (serialize_exact .decision D hd) hi)]

/-- One actual fixed table for transfer then equality compare. Both
transfer exits enter comparator start (the transfer actually gives YES).
The whole table is independent of generated key and stale destination. -/
def moveCompareCode : Code := branchCode moveCode Comparator.code 0 0

theorem moveCompare_legal : Legal .decision moveCompareCode :=
  branch_code_legal _ _ _ _ moveCode_legal code_legal (by decide) (by decide)

theorem moveCompare_parse : parseMarked .decision (markedCode .decision moveCompareCode)=some moveCompareCode :=
  serialize_exact _ _ moveCompare_legal

theorem moveCompare_prefix (key old F : Bits) (T : Nat) (hT : K key old≤T) :
    makeChain (step .decision (some moveCompareCode) F) (initialCfg key old T)
      (move_time key old) =
      (trace key old F T).map (branchCfg moveCode.q moveCode.q moveCode.q) := by
  exact branch_chain moveCode Comparator.code F (initialCfg key old T) 0 0 T 0
    (move_time key old) moveCode_legal (initial_inv key old F T)
    (fun j hj => move_live key old F T j hT hj) (by change 0<3; decide)

theorem moveCompare_entry (key old F : Bits) (T : Nat) (hT : K key old≤T) :
    (makeChain (step .decision (some moveCompareCode) F) (initialCfg key old T)
      (move_time key old)).getD (move_time key old) (initialCfg key old T)=
      shiftConfig moveCode.q (Comparator.cfg key T 0 0 0) := by
  rw [moveCompare_prefix key old F T hT]
  have hlen : (trace key old F T).length=move_time key old+1 := makeChain_length _ _ _
  have hrow : ((trace key old F T).map (branchCfg moveCode.q moveCode.q moveCode.q)).getD
      (move_time key old) (initialCfg key old T)=
        branchCfg moveCode.q moveCode.q moveCode.q
          ((trace key old F T).getD (move_time key old) (initialCfg key old T)) := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
      (by omega : move_time key old<(trace key old F T).length)]
  rw [hrow,move_places_key key old F T hT]
  rfl

def compareMoveTime (key old F : Bits) := move_time key old+elapsed key F
def compareMoveTrace (key old F : Bits) (T : Nat) : List Config :=
  makeChain (step .decision (some moveCompareCode) F) (initialCfg key old T)
    (compareMoveTime key old F)

theorem moveCompare_whole (key old F : Bits) (T : Nat) (hT : K key old≤T) :
    compareMoveTrace key old F T =
      ((trace key old F T).map (branchCfg moveCode.q moveCode.q moveCode.q)).take
        (move_time key old) ++ (cmpTrace key F T).map (shiftConfig moveCode.q) := by
  unfold compareMoveTrace compareMoveTime
  rw [makeChain_splice,moveCompare_entry key old F T hT,moveCompare_prefix key old F T hT]
  exact congrArg (_ ++ ·) (branch_suffix_chain moveCode Comparator.code F (Comparator.cfg key T 0 0 0)
    0 0 T 0 (elapsed key F) moveCode_legal code_legal
    (comparator_initial_inv key F T (by unfold K at hT; omega)))

/-- Full actual fixed-machine terminal verdict after data placement and
input comparison; both branches are genuine states. -/
theorem moveCompare_last (key old F : Bits) (T : Nat) (hT : K key old≤T) :
    ((compareMoveTrace key old F T).getD (compareMoveTime key old F) (initialCfg key old T)).state=
      if key=F then moveCompareCode.q else moveCompareCode.q+1 := by
  have hL : (((trace key old F T).map (branchCfg moveCode.q moveCode.q moveCode.q)).take
      (move_time key old)).length=move_time key old := by
    have he : (trace key old F T).length=move_time key old+1 := makeChain_length _ _ _
    simp [List.length_take,he]
  have hR : (cmpTrace key F T).length=elapsed key F+1 := makeChain_length _ _ _
  unfold compareMoveTime
  rw [moveCompare_whole key old F T hT,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega),hL,Nat.add_sub_cancel_left]
  have hh : ((cmpTrace key F T).map (shiftConfig moveCode.q))[elapsed key F]?.getD
      (initialCfg key old T)=shiftConfig moveCode.q
        ((cmpTrace key F T).getD (elapsed key F) (Comparator.cfg key T 0 0 0)) := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
      (by omega : elapsed key F<(cmpTrace key F T).length)]
  rw [hh,cmpTrace_last key F T (by unfold K at hT; omega)]
  by_cases he : key=F <;> simp [shiftConfig,Comparator.cfg,moveCompareCode,branchCode,moveCode,code,he]

theorem moveCompare_live (key old F : Bits) (T j : Nat) (hT : K key old≤T)
    (hj : j<compareMoveTime key old F) :
    ((compareMoveTrace key old F T).getD j (initialCfg key old T)).state<moveCompareCode.q := by
  have hL : (((trace key old F T).map (branchCfg moveCode.q moveCode.q moveCode.q)).take
      (move_time key old)).length=move_time key old := by
    have he : (trace key old F T).length=move_time key old+1 := makeChain_length _ _ _
    simp [List.length_take,he]
  have hR : (cmpTrace key F T).length=elapsed key F+1 := makeChain_length _ _ _
  rw [moveCompare_whole key old F T hT,List.getD_eq_getElem?_getD]
  by_cases hpre : j<move_time key old
  · have hlen : (trace key old F T).length=move_time key old+1 := makeChain_length _ _ _
    rw [List.getElem?_append_left (by omega),List.getElem?_take]
    simp only [hpre,if_pos]
    have hh : ((trace key old F T).map (branchCfg moveCode.q moveCode.q moveCode.q))[j]?.getD
       (initialCfg key old T)=branchCfg moveCode.q moveCode.q moveCode.q
         ((trace key old F T).getD j (initialCfg key old T)) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : j<(trace key old F T).length)]
    rw [hh,branch_live_id _ _ _ _ (move_live key old F T j hT hpre)]
    have h := move_live key old F T j hT hpre
    change ((trace key old F T).getD j (initialCfg key old T)).state<moveCode.q+code.q
    omega
  · have hpost : j-move_time key old<elapsed key F := by unfold compareMoveTime at hj; omega
    rw [List.getElem?_append_right (by omega),hL]
    have hh : ((cmpTrace key F T).map (shiftConfig moveCode.q))[j-move_time key old]?.getD
       (initialCfg key old T)=shiftConfig moveCode.q
         ((cmpTrace key F T).getD (j-move_time key old) (Comparator.cfg key T 0 0 0)) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
        (by omega : j-move_time key old<(cmpTrace key F T).length)]
    rw [hh]
    change moveCode.q+((cmpTrace key F T).getD (j-move_time key old) (Comparator.cfg key T 0 0 0)).state<
      moveCode.q+code.q
    exact Nat.add_lt_add_left (cmpTrace_live key F T _ (by unfold K at hT; omega) hpost) _

theorem moveCompare_elapsed (key old F : Bits) :
    compareMoveTime key old F≤2*K key old+min key.length F.length+5 := by
  have h:=cmpTrace_elapsed key F
  unfold compareMoveTime move_time
  omega

#print axioms initial_inv
#print axioms branch_suffix_row
#print axioms branch_suffix_rule
#print axioms branch_suffix_step
#print axioms branch_suffix_chain
#print axioms moveCompare_legal
#print axioms moveCompare_parse
#print axioms moveCompare_prefix
#print axioms moveCompare_entry
#print axioms moveCompare_whole
#print axioms moveCompare_last
#print axioms moveCompare_live
#print axioms moveCompare_elapsed
end ATG.PaperII.KeyMove

namespace ATG.PaperII.KeyMove
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator

/-- Exact full terminal configuration, retaining actual comparison-head
positions for a following native reset/repositioning routine. -/
theorem moveCompare_last_config (key old F : Bits) (T : Nat) (hT : K key old≤T) :
    (compareMoveTrace key old F T).getD (compareMoveTime key old F) (initialCfg key old T)=
      Comparator.cfg key T (if key=F then moveCompareCode.q else moveCompareCode.q+1)
        (common key F) (common key F+1) := by
  have hL : (((trace key old F T).map (branchCfg moveCode.q moveCode.q moveCode.q)).take
      (move_time key old)).length=move_time key old := by
    have he : (trace key old F T).length=move_time key old+1 := makeChain_length _ _ _
    simp [List.length_take,he]
  have hR : (cmpTrace key F T).length=elapsed key F+1 := makeChain_length _ _ _
  unfold compareMoveTime
  rw [moveCompare_whole key old F T hT,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega),hL,Nat.add_sub_cancel_left]
  have hh : ((cmpTrace key F T).map (shiftConfig moveCode.q))[elapsed key F]?.getD
      (initialCfg key old T)=shiftConfig moveCode.q
        ((cmpTrace key F T).getD (elapsed key F) (Comparator.cfg key T 0 0 0)) := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
      (by omega : elapsed key F<(cmpTrace key F T).length)]
  rw [hh,cmpTrace_last key F T (by unfold K at hT; omega)]
  by_cases he : key=F <;> simp [shiftConfig,Comparator.cfg,moveCompareCode,branchCode,moveCode,code,he]

/-- Fully dynamic generated-key dispatch into an arbitrary continuation:
the emitted native code does not depend on either data word, and all
actual pre-exit configurations agree with the checked move+compare path.
The selected entry label is live by supplied legal-state constraints. -/
theorem moveCompare_dispatch (D : Code) (yes no : Nat) (key old F : Bits) (T : Nat)
    (hD : Legal .decision D) (hy : yes<D.q) (hn : no<D.q) (hT : K key old≤T) :
    let C:=branchCode moveCompareCode D yes no
    let c:=initialCfg key old T
    let t:=compareMoveTime key old F
    let Z:=makeChain (step .decision (some C) F) c t
    parseMarked .decision (markedCode .decision C)=some C ∧
    (∀ j<t,(Z.getD j c).state<moveCompareCode.q) ∧
    Z.getD t c=Comparator.cfg key T (moveCompareCode.q+(if key=F then yes else no))
      (common key F) (common key F+1) := by
  intro C c t Z
  have hi : PaperI.Native.Inv .decision (some moveCompareCode) F T 0 c := by
    rcases initial_inv key old F T with ⟨_,h1,h2,h3,h4,h5,h6⟩
    exact ⟨by change 0≤6; decide,h1,h2,h3,h4,h5,h6⟩
  have hp:=serialize_exact _ _ (branch_code_legal moveCompareCode D yes no moveCompare_legal hD hy hn)
  have hZ : Z=(compareMoveTrace key old F T).map
      (branchCfg moveCompareCode.q (moveCompareCode.q+yes) (moveCompareCode.q+no)) :=
    branch_chain _ _ F c yes no T 0 t moveCompare_legal hi
      (fun j hj => moveCompare_live key old F T j hT hj) (by change 0<5; decide)
  have hlen : (compareMoveTrace key old F T).length=t+1 := makeChain_length _ _ _
  have hrow (j : Nat) (hj : j≤t) : Z.getD j c=branchCfg moveCompareCode.q
      (moveCompareCode.q+yes) (moveCompareCode.q+no) ((compareMoveTrace key old F T).getD j c) := by
    rw [hZ]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j<(compareMoveTrace key old F T).length)]
  refine ⟨hp,?_,?_⟩
  · intro j hj
    rw [hrow j (by omega),branch_live_id _ _ _ _ (moveCompare_live key old F T j hT hj)]
    exact moveCompare_live key old F T j hT hj
  · rw [hrow t (Nat.le_refl _),moveCompare_last_config key old F T hT]
    by_cases he : key=F <;> simp [branchCfg,branchDest,moveCompareCode,branchCode,moveCode,code,Comparator.cfg,he]

#print axioms moveCompare_last_config
#print axioms moveCompare_dispatch
end ATG.PaperII.KeyMove

namespace ATG.PaperII.KeyMove
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator

/-! Native head reset after comparison. The physical input left sentinel
is the stopping condition; the work head is clipped at its true origin.
Both the generated key and auxiliary blank tapes are preserved. -/
def resetRow (input work : Nat) : Row :=
  if input=0 then ⟨1,Comparator.actions work 1 1⟩
  else ⟨0,Comparator.actions work 0 0⟩
def resetCode : Code :=
  ⟨1,(List.range 972).map (fun j=>resetRow (j/243) ((j%243)/81))⟩

theorem resetRow_legal (input work : Nat) (hw : work<3) :
    rowOK .decision 1 (resetRow input work)=true := by
  unfold resetRow
  split <;> (apply (rowOK_iff _ _ _).mpr; simp [Comparator.actions,fields]; omega)

theorem resetCode_legal : Legal .decision resetCode := by
  refine ⟨by decide,by simp [resetCode,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  apply resetRow_legal
  have := Nat.mod_lt j (by decide : 0<243)
  omega

theorem resetCode_parse : parseMarked .decision (markedCode .decision resetCode)=some resetCode :=
  serialize_exact _ _ resetCode_legal

theorem reset_rule (key F : Bits) (T i ih : Nat) (hk : key.length≤T) :
    actualRule .decision resetCode F (Comparator.cfg key T 0 i ih)=
      resetRow (inputSymbol F ih) (symbol key i) := by
  have hU:=inputSymbol_bound F ih
  have hV:=symbol_lt key i
  have hrow : rowIndex .decision (Comparator.cfg key T 0 i ih).state
      (inputSymbol F (Comparator.cfg key T 0 i ih).inputHead)
      (scannedWork .decision (Comparator.cfg key T 0 i ih))=
      inputSymbol F ih*243+symbol key i*81 := by
    rw [scanned_exact key T 0 i ih hk]
    simp [rowIndex,scanCode,decision_scans,Comparator.cfg]
    omega
  let j:=inputSymbol F ih*243+symbol key i*81
  have hj : j<972 := by dsimp [j]; omega
  have hin : j/243=inputSymbol F ih := by dsimp [j]; omega
  have hw : j%243/81=symbol key i := by dsimp [j]; omega
  unfold actualRule resetCode
  rw [hrow]
  change ((List.range 972).map (fun j=>resetRow (j/243) ((j%243)/81))).getD j _=_
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,
    Option.map_some,Option.getD_some,hin,hw]

theorem reset_step (key F : Bits) (T i ih : Nat) (hk : key.length≤T)
    (hi : i≤T) (hh : 0<ih) (hF : ih≤F.length+1) :
    step .decision (some resetCode) F (Comparator.cfg key T 0 i ih)=
      Comparator.cfg key T 0 (i-1) (ih-1) := by
  rw [step]
  change (if 0<1 then applyRow .decision F (Comparator.cfg key T 0 i ih)
    (actualRule .decision resetCode F (Comparator.cfg key T 0 i ih)) else _) = _
  rw [if_pos (by decide),reset_rule key F T i ih hk]
  have hIn : inputSymbol F ih≠0 := by
    simp [inputSymbol,show ih≠0 by omega]
    split <;> simp [bitNat]
  have hr : resetRow (inputSymbol F ih) (symbol key i)=⟨0,Comparator.actions (symbol key i) 0 0⟩ := by
    simp [resetRow,hIn]
  rw [hr,apply_cmp key F T 0 i ih 0 0 0 hk hi]
  simp [moveHead,moveInput,Nat.min_eq_right (by omega : ih-1≤F.length+1)]

theorem reset_terminal_step (key F : Bits) (T : Nat) (hk : key.length≤T) :
    step .decision (some resetCode) F (Comparator.cfg key T 0 0 0)=
      Comparator.cfg key T 1 0 0 := by
  rw [step]
  change (if 0<1 then applyRow .decision F (Comparator.cfg key T 0 0 0)
    (actualRule .decision resetCode F (Comparator.cfg key T 0 0 0)) else _) = _
  rw [if_pos (by decide),reset_rule key F T 0 0 hk]
  change applyRow .decision F (Comparator.cfg key T 0 0 0) ⟨1,Comparator.actions (symbol key 0) 1 1⟩=_
  rw [apply_cmp key F T 0 0 0 1 1 1 hk (Nat.zero_le _)]
  rfl

def resetRows (key : Bits) (T i ih : Nat) : Nat→List Config
  | 0 => [Comparator.cfg key T 0 i ih]
  | n+1 => Comparator.cfg key T 0 i ih::resetRows key T (i-1) (ih-1) n

theorem reset_chain (key F : Bits) (T i ih n : Nat)
    (hk : key.length≤T) (hi : i≤T) (hh : n≤ih) (hF : ih≤F.length+1) :
    makeChain (step .decision (some resetCode) F) (Comparator.cfg key T 0 i ih) n =
      resetRows key T i ih n := by
  induction n generalizing i ih with
  | zero => rfl
  | succ n H =>
    rw [makeChain,reset_step key F T i ih hk hi (by omega) hF,resetRows,
      H (i-1) (ih-1) (by omega) (by omega) (by omega)]

theorem resetRows_getD (key : Bits) (T i ih n j : Nat) (hj : j≤n) (d : Config) :
    (resetRows key T i ih n).getD j d=Comparator.cfg key T 0 (i-j) (ih-j) := by
  induction n generalizing i ih j with
  | zero =>
    have he : j=0 := by omega
    subst j
    simp [resetRows]
  | succ n H =>
    cases j with
    | zero => simp [resetRows]
    | succ j =>
      have hh:=H (i-1) (ih-1) j (by omega)
      simpa [resetRows,show i-1-j=i-(j+1) by omega,
        show ih-1-j=ih-(j+1) by omega] using hh

/-- A comparison exit has heads i and i+1. The actual reset routine
terminates exactly i+2 steps later with both heads at zero. -/
theorem reset_last (key F : Bits) (T i : Nat) (hk : key.length≤T)
    (hi : i≤T) (hf : i≤F.length) :
    (makeChain (step .decision (some resetCode) F) (Comparator.cfg key T 0 i (i+1)) (i+2)).getD
      (i+2) (Comparator.cfg key T 0 i (i+1))=Comparator.cfg key T 1 0 0 := by
  have hh : (makeChain (step .decision (some resetCode) F) (Comparator.cfg key T 0 i (i+1))
      (i+1)).getD (i+1) (Comparator.cfg key T 0 i (i+1))=Comparator.cfg key T 0 0 0 := by
    rw [reset_chain key F T i (i+1) (i+1) hk hi (Nat.le_refl _) (by omega),
      resetRows_getD key T i (i+1) (i+1) (i+1) (Nat.le_refl _)]
    simp
  rw [show i+2=i+1+1 by omega,makeChain_splice,hh]
  have hlen : ((makeChain (step .decision (some resetCode) F) (Comparator.cfg key T 0 i (i+1))
      (i+1)).take (i+1)).length=i+1 := by simp [List.length_take,makeChain_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hlen,Nat.add_sub_cancel_left]
  simp [makeChain,reset_terminal_step key F T hk]

theorem reset_live (key F : Bits) (T i j : Nat) (hk : key.length≤T)
    (hi : i≤T) (hf : i≤F.length) (hj : j<i+2) :
    ((makeChain (step .decision (some resetCode) F) (Comparator.cfg key T 0 i (i+1)) (i+2)).getD
      j (Comparator.cfg key T 0 i (i+1))).state<resetCode.q := by
  rw [makeChain_getD_at _ _ _ _ _ (by omega),
    reset_chain key F T i (i+1) j hk hi (by omega) (by omega),
    resetRows_getD key T i (i+1) j j (Nat.le_refl _)]
  change 0<1
  decide

#print axioms resetRow_legal
#print axioms resetCode_legal
#print axioms resetCode_parse
#print axioms reset_rule
#print axioms reset_step
#print axioms reset_terminal_step
#print axioms reset_chain
#print axioms resetRows_getD
#print axioms reset_last
#print axioms reset_live
end ATG.PaperII.KeyMove

namespace ATG.PaperII.KeyMove
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator

/-- Compile an actual generator table before the data-placement/comparison
continuation. The generator must leave the real physical tapes in the
specified layout at its actual first terminal time. -/
def generatedComposite (G : Code) : Code := branchCode G moveCompareCode 0 0

theorem generatedComposite_legal (G : Code) (hG : Legal .decision G) :
    Legal .decision (generatedComposite G) :=
  branch_code_legal _ _ _ _ hG moveCompare_legal (by decide) (by decide)

theorem generatedComposite_origin (G : Code) (T : Nat) (hG : Legal .decision G) :
    initial .decision (some (generatedComposite G)) T=initial .decision (some G) T := by
  have nonempty (C : Code) (h : Legal .decision C) : C.rows.isEmpty=false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have h0 : C.rows.length=0 := by simpa using hh
    rw [h.2.1,decision_scans] at h0
    have hp:=h.1
    omega
  simp [initial,nonempty G hG,nonempty (generatedComposite G) (generatedComposite_legal G hG)]

/-- Real generator-to-placement handoff: the whole compiled trajectory
equals actual generator prefix (last exit removed) followed by the actual
shifted movement/comparison continuation, with true common initial origin.
No arbitrary tape snapshot is accepted as a generator trace. -/
theorem generatedComposite_chain (G : Code) (key old F : Bits) (n T : Nat)
    (hG : Legal .decision G) (_hT : K key old≤T) (hn : 0<n)
    (hLive : ∀ j<n, ((makeChain (step .decision (some G) F)
      (initial .decision (some G) T) n).getD j (initial .decision (some G) T)).state<G.q)
    (hGenerated :
      (makeChain (step .decision (some G) F) (initial .decision (some G) T) n).getD n
        (initial .decision (some G) T)=shiftConfig G.q (initialCfg key old T)) :
    let P:=makeChain (step .decision (some G) F) (initial .decision (some G) T) n
    makeChain (step .decision (some (generatedComposite G)) F)
      (initial .decision (some (generatedComposite G)) T) (n+compareMoveTime key old F) =
        (P.map (branchCfg G.q G.q G.q)).take n ++
          (compareMoveTrace key old F T).map (shiftConfig G.q) := by
  intro P
  have hInit:=generatedComposite_origin G T hG
  have hzero : (initial .decision (some G) T).state<G.q := by
    have hz := hLive 0 hn
    rw [makeChain_getD_at _ _ _ _ _ (Nat.zero_le _)] at hz
    simpa [makeChain] using hz
  have hchain : makeChain (step .decision (some (generatedComposite G)) F)
      (initial .decision (some G) T) n=P.map (branchCfg G.q G.q G.q) :=
    branch_chain G moveCompareCode F (initial .decision (some G) T) 0 0 T 0 n hG
      (PaperI.Native.initial_inv .decision (some G) F T) hLive hzero
  have hlen : P.length=n+1 := makeChain_length _ _ _
  have hentry : ((P.map (branchCfg G.q G.q G.q)).getD n (initial .decision (some G) T)) =
      shiftConfig G.q (initialCfg key old T) := by
    have hrow : ((P.map (branchCfg G.q G.q G.q)).getD n (initial .decision (some G) T)) =
        branchCfg G.q G.q G.q (P.getD n (initial .decision (some G) T)) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : n<P.length)]
    rw [hrow,hGenerated]
    simp [branchCfg,branchDest,shiftConfig,initialCfg,cfg]
  have hi : PaperI.Native.Inv .decision (some moveCompareCode) F T 0 (initialCfg key old T) := by
    rcases initial_inv key old F T with ⟨_,h1,h2,h3,h4,h5,h6⟩
    exact ⟨by change 0≤6; decide,h1,h2,h3,h4,h5,h6⟩
  rw [hInit,makeChain_splice,hchain,hentry]
  exact congrArg (_ ++ ·)
    (branch_suffix_chain G moveCompareCode F (initialCfg key old T) 0 0 T 0
      (compareMoveTime key old F) hG moveCompare_legal hi)

#print axioms generatedComposite_legal
#print axioms generatedComposite_origin
#print axioms generatedComposite_chain
end ATG.PaperII.KeyMove

namespace ATG.PaperII.KeyMove
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.Comparator

/-- Real terminal history from a genuine native generator’s supplied
first exit and physical key layout. The compiled code itself is independent
of the resulting key and stale destination contents. -/
theorem generatedComposite_terminal (G : Code) (key old F : Bits) (n : Nat)
    (hG : Legal .decision G) (hn : 0<n)
    (hLive : let T:=n+compareMoveTime key old F
      ∀ j<n, ((makeChain (step .decision (some G) F)
        (initial .decision (some G) T) n).getD j (initial .decision (some G) T)).state<G.q)
    (hGenerated : let T:=n+compareMoveTime key old F
      (makeChain (step .decision (some G) F) (initial .decision (some G) T) n).getD n
        (initial .decision (some G) T)=shiftConfig G.q (initialCfg key old T)) :
    let T:=n+compareMoveTime key old F
    ∃ Z z,
      firstTerminalRows .decision (generatedComposite G) F T Z ∧
      checkPackedTrace .decision (markedCode .decision (generatedComposite G)) (mark F) T z=true ∧
      (Z.getD T (initial .decision (some (generatedComposite G)) T)).state =
        if key=F then (generatedComposite G).q else (generatedComposite G).q+1 := by
  intro T
  let init:=initial .decision (some (generatedComposite G)) T
  let P:=makeChain (step .decision (some G) F) (initial .decision (some G) T) n
  let S:=compareMoveTrace key old F T
  let Z:=makeChain (step .decision (some (generatedComposite G)) F) init T
  have hk : K key old≤T := by dsimp [T,compareMoveTime,move_time]; omega
  have hz : checkRows .decision (some (generatedComposite G)) F T Z=true :=
    (checkRows_exact _ _ _ _ _).mpr
      ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have hp := serialize_exact _ _ (generatedComposite_legal G hG)
  have hpack:=checked_packed_roundtrip_valid hp hz
  have hZ : Z=(P.map (branchCfg G.q G.q G.q)).take n ++ S.map (shiftConfig G.q) :=
    generatedComposite_chain G key old F n T hG hk hn hLive hGenerated
  have hP : P.length=n+1 := makeChain_length _ _ _
  have hL : ((P.map (branchCfg G.q G.q G.q)).take n).length=n := by
    simp [List.length_take,hP]
  have hS : S.length=compareMoveTime key old F+1 := makeChain_length _ _ _
  have hprefix (j : Nat) (hj : j<n) :
      Z.getD j init=branchCfg G.q G.q G.q (P.getD j (initial .decision (some G) T)) := by
    rw [hZ,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),List.getElem?_take]
    simp [hj,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : j<P.length)]
  have hsuffix (j : Nat) (hj : j≤compareMoveTime key old F) :
      Z.getD (n+j) init=shiftConfig G.q (S.getD j (initialCfg key old T)) := by
    rw [hZ,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hL,Nat.add_sub_cancel_left]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : j<S.length)]
  have hlast : (Z.getD T init).state=
      if key=F then (generatedComposite G).q else (generatedComposite G).q+1 := by
    change (Z.getD (n+compareMoveTime key old F) init).state=_
    rw [hsuffix _ (Nat.le_refl _),moveCompare_last_config key old F T hk]
    by_cases he:key=F <;> simp [generatedComposite,branchCode,shiftConfig,Comparator.cfg,he,Nat.add_assoc]
  refine ⟨Z,_,⟨(checkRows_exact _ _ _ _ _).mp hz,by omega,?_,?_⟩,hpack,hlast⟩
  · intro j hj
    by_cases hpre:j<n
    · rw [hprefix j hpre,branch_live_id _ _ _ _ (hLive j hpre)]
      have hh : (P.getD j (initial .decision (some G) T)).state<G.q := hLive j hpre
      change (P.getD j (initial .decision (some G) T)).state<G.q+moveCompareCode.q
      omega
    · have hpost : j-n<compareMoveTime key old F := by dsimp [T] at hj; omega
      rw [show j=n+(j-n) by omega,hsuffix _ (by omega)]
      change G.q+(S.getD (j-n) (initialCfg key old T)).state<G.q+moveCompareCode.q
      exact Nat.add_lt_add_left (moveCompare_live key old F T _ hk hpost) _
  · rw [hlast]
    by_cases he:key=F <;> simp [he]

#print axioms generatedComposite_terminal
end ATG.PaperII.KeyMove
