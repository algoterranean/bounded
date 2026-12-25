import PaperIHardNativeMachine

/-! Actual standard finite trajectory of the Paper I short-trie / layered
path table. Both long and short cases concern genuine native step rows. -/
namespace PaperI.HardNative
open PaperI.Native ATGPaperIIIModNative
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
noncomputable section

def trieNode (F : Bits) : Nat→Nat
  | 0=>1
  | t+1=>2*trieNode F t+bitNat (F.getD t false)

theorem trieNode_bounds (F : Bits) (t : Nat) :
    2^t≤trieNode F t ∧ trieNode F t<2^(t+1) := by
  induction t with
  | zero=>simp [trieNode]
  | succ t ih=>
    have hbit : bitNat (F.getD t false)≤1 := by cases F.getD t false <;> decide
    simp only [trieNode,pow_succ] at *
    omega

def runAt (L : Layout) (F : Bits) (T : Nat) : Nat→Config
  | 0=>initial .search (some (code L)) T
  | t+1=>step .search (some (code L)) F (runAt L F T t)

theorem move_right (n hd : Nat) (h : hd≤n) :
    moveInput n hd 2=hd+1 := by
  unfold moveInput moveHead
  rw [min_eq_right (by omega)]
  omega

theorem move_still (n hd : Nat) (h : hd≤n+1) : moveInput n hd 1=hd := by
  unfold moveInput moveHead
  rw [show hd+1-1=hd by omega,min_eq_right h]

theorem runAt_first (L : Layout) (H : Fits L) (F : Bits) (T : Nat) :
    runAt L F T 1=cfg T 1 1 [] := by
  rw [runAt,runAt,cfg_initial L H]
  have hp : plan L 0 (inputSymbol F 0)=⟨1,2,0⟩ := by simp [plan]
  have hq:=qpos L H
  have hq' : 1≤L.q+1 := by omega
  rw [cfg_step L F T 0 0 [] hq _ hp hq' (by simp) (by simp),move_right _ _ (by omega)]
  rfl

theorem trie_data_plan (L : Layout) (F : Bits) (t : Nat) (ht : t<L.h) (hn : t<F.length) :
    plan L (trieNode F t) (inputSymbol F (t+1))=⟨trieNode F (t+1),2,0⟩ := by
  obtain ⟨hl,hu⟩:=trieNode_bounds F t
  have hpos : trieNode F t≠0 := by have := Nat.pow_pos (by decide : 0<2) (n:=t);omega
  have hu' : trieNode F t<2^L.h := hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hu'' : trieNode F t<trieEnd L := hu'.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hi : inputSymbol F (t+1)=bitNat (F.getD t false)+1 := by
    simp [inputSymbol,show t+1≤F.length by omega]
  rw [hi]
  have hb : bitNat (F.getD t false)+1=1 ∨ bitNat (F.getD t false)+1=2 := by
    cases F.getD t false <;> simp [bitNat]
  have h3 : bitNat (F.getD t false)+1≠3 := by omega
  simp only [plan,hpos,if_false,hu'',if_true,h3,hb,hu',trieNode,Nat.add_sub_cancel]

theorem runAt_trie (L : Layout) (H : Fits L) (F : Bits) (T t : Nat)
    (ht : t≤L.h) (hn : t≤F.length) :
    runAt L F T (t+1)=cfg T (trieNode F t) (t+1) [] := by
  induction t with
  | zero=>exact runAt_first L H F T
  | succ t ih=>
    have ht' : t<L.h := by omega
    have hn' : t<F.length := by omega
    have hd : trieNode F t<trieEnd L := (trieNode_bounds F t).2.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hd' : trieNode F (t+1)<trieEnd L := (trieNode_bounds F (t+1)).2.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [runAt,ih ht'.le hn'.le]
    rw [cfg_step L F T _ _ [] (trie_live L H _ hd) _ (trie_data_plan L F t ht' hn')
      (by change trieNode F (t+1)≤L.q+1; have := trie_live L H _ hd';omega) (by simp) (by simp),
      move_right _ _ (by omega)]
    rfl

theorem trie_long_plan (L : Layout) (F : Bits) (hn : L.h<F.length) :
    plan L (trieNode F L.h) (inputSymbol F (L.h+1))=⟨pathState L 0 0,1,0⟩ := by
  obtain ⟨hl,hu⟩:=trieNode_bounds F L.h
  have hp : trieNode F L.h≠0 := by have := Nat.pow_pos (by decide : 0<2) (n:=L.h);omega
  have hi : inputSymbol F (L.h+1)=bitNat (F.getD L.h false)+1 := by
    simp [inputSymbol,show L.h+1≤F.length by omega]
  rw [hi]
  have hb : bitNat (F.getD L.h false)+1=1 ∨ bitNat (F.getD L.h false)+1=2 := by
    cases F.getD L.h false <;> simp [bitNat]
  have h3 : bitNat (F.getD L.h false)+1≠3 := by omega
  have hu' : trieNode F L.h<trieEnd L := hu
  simp only [plan,hp,if_false,hu',if_true,h3,hb,not_lt.mpr hl]

theorem runAt_long_enter (L : Layout) (H : Fits L) (F : Bits) (T : Nat) (hn : L.h<F.length) :
    runAt L F T (L.h+2)=cfg T (pathState L 0 0) (L.h+1) [] := by
  rw [show L.h+2=(L.h+1)+1 by omega,runAt,runAt_trie L H F T L.h le_rfl hn.le]
  have hlive := trie_live L H _ (trieNode_bounds F L.h).2
  have hdest := (path_live L H 0 0 (Nat.zero_le _) H.npos).2
  rw [cfg_step L F T _ _ [] hlive _ (trie_long_plan L F hn) (by change pathState L 0 0≤L.q+1;omega) (by simp) (by simp)]
  rw [move_still _ _ (by omega)]
  rfl

def pathVertex (L : Layout) : Nat→Nat
  | 0=>0
  | j+1=>L.next j (pathVertex L j)

theorem pathVertex_bound (L : Layout) (H : Fits L) (j : Nat) (hj : j≤L.k) :
    pathVertex L j<L.N := by
  induction j with
  | zero=>exact H.npos
  | succ j ih=>exact H.next_lt j (by omega) _ (ih (by omega))

theorem path_next_plan (L : Layout) (H : Fits L) (j v i : Nat)
    (hj : j<L.k) (hv : v<L.N) :
    plan L (pathState L j v) i=⟨pathState L (j+1) (L.next j v),1,0⟩ := by
  have hpath := (path_live L H j v hj.le hv).1
  have hbase : pathBase L≤pathState L j v := by unfold pathState;omega
  have htrie : trieEnd L≤pathState L j v := (pathBase_ge L).trans hbase
  have hp : pathState L j v≠0 := by have := trieEnd_pos L;omega
  obtain ⟨hd,hm⟩:=path_decode L j v hv
  simp only [plan,hp,if_false,not_lt.mpr htrie,not_lt.mpr hbase,hpath,if_true,hd,hm,hj]

theorem runAt_long_path (L : Layout) (H : Fits L) (F : Bits) (T j : Nat)
    (hn : L.h<F.length) (hj : j≤L.k) :
    runAt L F T (L.h+2+j)=cfg T (pathState L j (pathVertex L j)) (L.h+1) [] := by
  induction j with
  | zero=>exact runAt_long_enter L H F T hn
  | succ j ih=>
    have hj' : j<L.k := by omega
    have hv := pathVertex_bound L H j hj'.le
    have hnxt := H.next_lt j hj' _ hv
    have hdest := (path_live L H (j+1) _ hj hnxt).2
    rw [show L.h+2+(j+1)=L.h+2+j+1 by omega,runAt,ih hj'.le]
    rw [cfg_step L F T _ _ [] (path_live L H j _ hj'.le hv).2 _
      (path_next_plan L H j _ _ hj' hv) (by change pathState L (j+1) (L.next j (pathVertex L j))≤L.q+1;omega) (by simp) (by simp),
      move_still _ _ (by omega)]
    rfl

theorem path_last_plan (L : Layout) (H : Fits L) (v i : Nat) (hv : v<L.N) :
    plan L (pathState L L.k v) i=idleReject L := by
  have hpath := (path_live L H L.k v le_rfl hv).1
  have hbase : pathBase L≤pathState L L.k v := by unfold pathState;omega
  have htrie : trieEnd L≤pathState L L.k v := (pathBase_ge L).trans hbase
  have hp : pathState L L.k v≠0 := by have := trieEnd_pos L;omega
  obtain ⟨hd,hm⟩:=path_decode L L.k v hv
  simp only [plan,hp,if_false,not_lt.mpr htrie,not_lt.mpr hbase,hpath,if_true,hd,hm,lt_irrefl]

theorem runAt_long_reject (L : Layout) (H : Fits L) (F : Bits) (T : Nat)
    (hn : L.h<F.length) :
    runAt L F T (L.h+3+L.k)=cfg T (L.q+1) (L.h+1) [] := by
  rw [show L.h+3+L.k=L.h+2+L.k+1 by omega,runAt,runAt_long_path L H F T L.k hn le_rfl]
  have hv:=pathVertex_bound L H L.k le_rfl
  have hs: (pathState L L.k (pathVertex L L.k))<L.q := (path_live L H L.k _ le_rfl hv).2
  rw [cfg_step L F T _ _ [] hs _ (path_last_plan L H _ _ hv) (by simp [idleReject])
    (by simp [idleReject]) (by simp [idleReject])]
  have hstill:=move_still F.length (L.h+1) (by omega)
  simp [idleReject,hstill,appendAction]

theorem runAt_freeze (L : Layout) (F : Bits) (T t u : Nat) (h : t≤u)
    (ht : L.q≤(runAt L F T t).state) : runAt L F T u=runAt L F T t := by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le h
  induction v with
  | zero=>rfl
  | succ v ih=>
    rw [show t+(v+1)=t+v+1 by omega,runAt,ih (by omega)]
    exact terminal_frozen ht

theorem long_clock_covers (L : Layout) (n j : Nat) (hn : L.h<n) (hj : 2≤j)
    (hk : L.k≤L.h+1) : L.h+3+L.k≤(n+2)^j := by
  have h : L.h+3+L.k≤(n+2)^2 := by nlinarith
  exact h.trans (Nat.pow_le_pow_right (by omega : 0<n+2) hj)

#print axioms trieNode_bounds
#print axioms move_right
#print axioms move_still
#print axioms runAt_first
#print axioms trie_data_plan
#print axioms runAt_trie
#print axioms trie_long_plan
#print axioms runAt_long_enter
#print axioms pathVertex_bound
#print axioms path_next_plan
#print axioms runAt_long_path
#print axioms path_last_plan
#print axioms runAt_long_reject
#print axioms runAt_freeze
#print axioms long_clock_covers
end
end PaperI.HardNative
