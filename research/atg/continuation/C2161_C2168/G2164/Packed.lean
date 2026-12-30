import G2164base
namespace ATG.G2164
open ATG.PaperI.Native ATG.G2156
set_option maxHeartbeats 5000000

abbrev Tape:=Nat→Nat
abbrev Heads:=Fin 2→Nat
abbrev Stores:=Fin 2→Tape
def cellSet (a:Tape) (p x:Nat):Tape:=fun i=>if i=p then x else a i
def pos (i:Nat) (t:Fin 2) (f:Nat):Nat:=5*i+1+2*t.val+f
def valTape (xs:List Nat):Tape:=fun i=>xs.getD i 0

theorem pos_inj (i j f g:Nat) (t u:Fin 2) (hf:f<2) (hg:g<2)
 (he:pos i t f=pos j u g):i=j ∧ t=u ∧ f=g := by
 have ht:=t.isLt;have hu:=u.isLt
 unfold pos at he
 have hij:i=j:=by omega
 have htu:t.val=u.val:=by omega
 exact ⟨hij,Fin.ext htu,by omega⟩

theorem pos_inside (i L f:Nat) (t:Fin 2) (hi:i<L) (hf:f<2):pos i t f<5*L := by
 have ht:=t.isLt
 unfold pos
 omega

theorem marker_ne (i j f:Nat) (t:Fin 2) (hf:f<2):5*i≠pos j t f := by
 have ht:=t.isLt
 unfold pos
 by_cases hh:i≤j <;> omega

structure PackedOK (L:Nat) (a:Tape) (h:Heads) (v:Stores):Prop where
 live : ∀ t,h t<L
 marker : ∀ i<L,a (5*i)=if i=0 then 2 else 1
 symbol : ∀ i<L,∀ t,a (pos i t 0)=v t i
 flag : ∀ i<L,∀ t,a (pos i t 1)=if h t=i then 2 else 1
 blank : ∀ p,5*L≤p→a p=0
 virtBlank : ∀ t i,L≤i→v t i=0

def writeV (v:Stores) (t:Fin 2) (j x:Nat):Stores:=
 fun u=>if u=t then cellSet (v u) j x else v u

def writePacked (a:Tape) (h:Heads) (t:Fin 2) (x:Nat):Tape :=
 cellSet a (pos (h t) t 0) x

theorem writePacked_ok {L a h v} (H:PackedOK L a h v) (t:Fin 2) (x:Nat):
 PackedOK L (writePacked a h t x) h (writeV v t (h t) x) := by
 refine ⟨H.live,?_,?_,?_,?_,?_⟩
 · intro i hi
   simp[writePacked,cellSet,marker_ne i (h t) 0 t (by decide),H.marker i hi]
 · intro i hi u
   by_cases hu:u=t
   · subst u
     by_cases he:i=h t
     · subst i
       simp[writePacked,writeV,cellSet]
     · have hp:pos i t 0≠pos (h t) t 0:=fun h=>he (pos_inj _ _ _ _ _ _ (by decide) (by decide) h).1
       simp[writePacked,writeV,cellSet,he,hp,H.symbol i hi t]
   · have hp:pos i u 0≠pos (h t) t 0:=fun h=>hu (pos_inj _ _ _ _ _ _ (by decide) (by decide) h).2.1
     simp[writePacked,writeV,cellSet,hu,hp,H.symbol i hi u]
 · intro i hi u
   have hp:pos i u 1≠pos (h t) t 0:=fun he=>by
     have hh:1=0:=(pos_inj _ _ _ _ _ _ (by decide) (by decide) he).2.2
     omega
   simp[writePacked,cellSet,hp,H.flag i hi u]
 · intro i hi
   have hp:=pos_inside (h t) L 0 t (H.live t) (by decide)
   have he:i≠pos (h t) t 0:=by omega
   simp[writePacked,cellSet,he,H.blank i hi]
 · intro u i hi
   have he:i≠h t:=by have hh:=H.live t;omega
   by_cases hu:u=t
   · subst u;simp[writeV,cellSet,he,H.virtBlank _ _ hi]
   · simp[writeV,hu,H.virtBlank _ _ hi]

def moveV (h:Heads) (t:Fin 2) (j:Nat):Heads:=fun u=>if u=t then j else h u

-- The actual write of flag2 at the current flag for stay or clamped
-- left differs from moving: then flag1 old and flag2 destination.
def movePacked (a:Tape) (h:Heads) (t:Fin 2) (j:Nat):Tape :=
 if j=h t then cellSet a (pos (h t) t 1) 2
 else cellSet (cellSet a (pos (h t) t 1) 1) (pos j t 1) 2

theorem movePacked_ok {L a h v} (H:PackedOK L a h v) (t:Fin 2) (j:Nat) (hj:j<L):
 PackedOK L (movePacked a h t j) (moveV h t j) v := by
 refine ⟨?_,?_,?_,?_,?_,H.virtBlank⟩
 · intro u
   by_cases hu:u=t
   · simp[moveV,hu,hj]
   · simp[moveV,hu,H.live u]
 · intro i hi
   have h0:=marker_ne i (h t) 1 t (by decide)
   have h1:=marker_ne i j 1 t (by decide)
   by_cases hh:j=h t <;> simp[movePacked,cellSet,hh,h0,h1,H.marker i hi]
 · intro i hi u
   have h0:pos i u 0≠pos (h t) t 1:=fun e=>by
     have hh:0=1:=(pos_inj _ _ _ _ _ _ (by decide) (by decide) e).2.2
     omega
   have h1:pos i u 0≠pos j t 1:=fun e=>by
     have hh:0=1:=(pos_inj _ _ _ _ _ _ (by decide) (by decide) e).2.2
     omega
   by_cases hh:j=h t <;> simp[movePacked,cellSet,hh,h0,h1,H.symbol i hi u]
 · intro i hi u
   by_cases hu:u=t
   · subst u
     by_cases hh:j=h t
     · subst j
       by_cases he:i=h t
       · subst i;simp[movePacked,moveV,cellSet]
       · have hp:pos i t 1≠pos (h t) t 1:=fun e=>he (pos_inj _ _ _ _ _ _ (by decide) (by decide) e).1
         simp[movePacked,moveV,cellSet,hp,H.flag i hi t,he,Ne.symm he]
     · by_cases he:i=j
       · subst i;simp[movePacked,moveV,cellSet,hh]
       · have hp:pos i t 1≠pos j t 1:=fun e=>he (pos_inj _ _ _ _ _ _ (by decide) (by decide) e).1
         by_cases hold:i=h t
         · subst i;simp[movePacked,moveV,cellSet,hh,hp]
         · have hp0:pos i t 1≠pos (h t) t 1:=fun e=>hold (pos_inj _ _ _ _ _ _ (by decide) (by decide) e).1
           simp[movePacked,moveV,cellSet,hh,hp,hp0,H.flag i hi t,he,Ne.symm he,hold,Ne.symm hold]
   · have h0:pos i u 1≠pos (h t) t 1:=fun e=>hu (pos_inj _ _ _ _ _ _ (by decide) (by decide) e).2.1
     have h1:pos i u 1≠pos j t 1:=fun e=>hu (pos_inj _ _ _ _ _ _ (by decide) (by decide) e).2.1
     by_cases hh:j=h t <;> simp[movePacked,moveV,cellSet,hu,hh,h0,h1,H.flag i hi u]
 · intro i hi
   have h0:=pos_inside (h t) L 1 t (H.live t) (by decide)
   have h1:=pos_inside j L 1 t hj (by decide)
   have e0:i≠pos (h t) t 1:=by omega
   have e1:i≠pos j t 1:=by omega
   by_cases hh:j=h t <;> simp[movePacked,cellSet,hh,e0,e1,H.blank i hi]

-- D1994 append writes literal block (1,0,1,0,1), one paid blank
-- virtual cell for both packed tapes, before either head movement.
def appendBlank (a:Tape) (L:Nat):Tape :=
 cellSet (cellSet (cellSet (cellSet (cellSet a (5*L) 1) (5*L+1) 0) (5*L+2) 1) (5*L+3) 0) (5*L+4) 1

theorem append_below (a:Tape) (L i:Nat) (hi:i<5*L):
 appendBlank a L i=a i := by
 have h0:i≠5*L:=by omega
 have h1:i≠5*L+1:=by omega
 have h2:i≠5*L+2:=by omega
 have h3:i≠5*L+3:=by omega
 have h4:i≠5*L+4:=by omega
 simp[appendBlank,cellSet,h0,h1,h2,h3,h4]

theorem append_above (a:Tape) (L i:Nat) (hi:5*(L+1)≤i):
 appendBlank a L i=a i := by
 have h0:i≠5*L:=by omega
 have h1:i≠5*L+1:=by omega
 have h2:i≠5*L+2:=by omega
 have h3:i≠5*L+3:=by omega
 have h4:i≠5*L+4:=by omega
 simp[appendBlank,cellSet,h0,h1,h2,h3,h4]

theorem append_marker (a:Tape) (L:Nat):appendBlank a L (5*L)=1 := by
 simp[appendBlank,cellSet]

theorem append_symbol (a:Tape) (L:Nat) (t:Fin 2):appendBlank a L (pos L t 0)=0 := by
 have ht:=t.isLt
 have h:t.val=0∨t.val=1:=by omega
 rcases h with h|h <;> simp[appendBlank,pos,cellSet,h]

theorem append_flag (a:Tape) (L:Nat) (t:Fin 2):appendBlank a L (pos L t 1)=1 := by
 have ht:=t.isLt
 have h:t.val=0∨t.val=1:=by omega
 rcases h with h|h <;> simp[appendBlank,pos,cellSet,h] <;> omega

theorem appendBlank_ok {L a h v} (H:PackedOK L a h v):
 PackedOK (L+1) (appendBlank a L) h v := by
 refine ⟨fun t=>by have hh:=H.live t;omega,?_,?_,?_,?_,?_⟩
 · intro i hi
   by_cases he:i<L
   · rw[append_below _ _ _ (by omega),H.marker i he]
   · have e:i=L:=by omega
     subst i
     have hh:0<L:=Nat.zero_lt_of_lt (H.live ⟨0,by decide⟩)
     simp[append_marker,show L≠0 by omega]
 · intro i hi t
   by_cases he:i<L
   · rw[append_below _ _ _ (pos_inside _ _ _ _ he (by decide)),H.symbol i he t]
   · have e:i=L:=by omega
     subst i
     rw[append_symbol,H.virtBlank _ _ (Nat.le_refl _)]
 · intro i hi t
   by_cases he:i<L
   · rw[append_below _ _ _ (pos_inside _ _ _ _ he (by decide)),H.flag i he t]
   · have e:i=L:=by omega
     subst i
     have hh:=H.live t
     simp[append_flag,show h t≠L by omega]
 · intro i hi
   rw[append_above _ _ _ hi,H.blank _ (by omega)]
 · intro t i hi
   exact H.virtBlank t i (by omega)

theorem move_inside_new (h L a:Nat) (hh:h<L) (ha:a<3):moveHead h a<L+1 := by
 unfold moveHead
 omega

theorem moveflag_branch (h a:Nat) (ha:a<3):
 moveHead h a=h ↔ a=1∨(a=0∧h=0) := by
 unfold moveHead
 omega

-- Both packed virtual writes and moves occur in the literal D1994
-- order, after one genuine fresh block append. Index shift does not
-- alias the other virtual tape's data or flag.
def updatePacked (a:Tape) (L:Nat) (h:Heads) (v:Stores) (w:Fin 2→Nat) (d:Fin 2→Nat) :
 Tape×Heads×Stores :=
 let t0:Fin 2:=⟨0,by decide⟩
 let t1:Fin 2:=⟨1,by decide⟩
 let a0:=appendBlank a L
 let b0:=writePacked a0 h t0 (w t0)
 let v0:=writeV v t0 (h t0) (w t0)
 let h0:=moveV h t0 (moveHead (h t0) (d t0))
 let b1:=movePacked b0 h t0 (moveHead (h t0) (d t0))
 let b2:=writePacked b1 h0 t1 (w t1)
 let v1:=writeV v0 t1 (h0 t1) (w t1)
 let h1:=moveV h0 t1 (moveHead (h0 t1) (d t1))
 let b3:=movePacked b2 h0 t1 (moveHead (h0 t1) (d t1))
 (b3,h1,v1)

theorem updatePacked_actual {L a h v} (H:PackedOK L a h v) (w d:Fin 2→Nat)
 (hd:∀ t,d t<3):
 let (b,_,_):=updatePacked a L h v w d
 PackedOK (L+1) b (fun t=>moveHead (h t) (d t)) (fun t=>cellSet (v t) (h t) (w t)) := by
 let t0:Fin 2:=⟨0,by decide⟩
 let t1:Fin 2:=⟨1,by decide⟩
 have h0:=appendBlank_ok H
 have h1:=writePacked_ok h0 t0 (w t0)
 have h2:=movePacked_ok h1 t0 (moveHead (h t0) (d t0)) (move_inside_new _ _ _ (H.live _) (hd _))
 have h3:=writePacked_ok h2 t1 (w t1)
 have h4:=movePacked_ok h3 t1 (moveHead ((moveV h t0 (moveHead (h t0) (d t0))) t1) (d t1))
   (by exact move_inside_new _ _ _ (by simpa[moveV,t0,t1] using H.live t1) (hd _))
 change PackedOK (L+1) _ _ _ at h4
 have he:moveV (moveV h t0 (moveHead (h t0) (d t0))) t1
     (moveHead (moveV h t0 (moveHead (h t0) (d t0)) t1) (d t1))=
     (fun t=>moveHead (h t) (d t)) := by
   funext t
   have ht:t=t0∨t=t1:=by
     have ht:=t.isLt
     have h:t.val=0∨t.val=1:=by omega
     rcases h with h|h
     · exact Or.inl (Fin.ext h)
     · exact Or.inr (Fin.ext h)
   rcases ht with rfl|rfl <;> simp[moveV,t0,t1]
 have hv:writeV (writeV v t0 (h t0) (w t0)) t1
     (moveV h t0 (moveHead (h t0) (d t0)) t1) (w t1)=
     (fun t=>cellSet (v t) (h t) (w t)) := by
   funext t
   have ht:t=t0∨t=t1:=by
     have ht:=t.isLt
     have h:t.val=0∨t.val=1:=by omega
     rcases h with h|h
     · exact Or.inl (Fin.ext h)
     · exact Or.inr (Fin.ext h)
   rcases ht with rfl|rfl <;> simp[writeV,moveV,t0,t1]
 rw[he,hv] at h4
 exact h4

-- Gather scans all paid packed blocks, not just the first head. The
-- actual D1994 gh/gf loops reject duplicate flag2, flag other than
-- 1/2, and stop at the paid trailing zero marker.
def gatherOne (a:Tape) (t:Fin 2):Nat→Nat→Option Nat→Option Nat
 | 0,i,seen=>if a (5*i)=0 then seen else none
 | k+1,i,seen=>
   if a (5*i)=1 || a (5*i)=2 then
     if a (pos i t 1)=2 then
       if seen.isSome then none else gatherOne a t k (i+1) (some (a (pos i t 0)))
     else if a (pos i t 1)=1 then gatherOne a t k (i+1) seen else none
   else none

theorem gather_remaining {L a h v} (H:PackedOK L a h v) (t:Fin 2) (k i:Nat)
 (hl:i+k=L):
 gatherOne a t k i (if h t<i then some (v t (h t)) else none)=some (v t (h t)) := by
 induction k generalizing i with
 | zero=>
   have he:i=L:=by omega
   subst i
   have hh:=H.live t
   have hb:=H.blank (5*L) (Nat.le_refl _)
   simp[gatherOne,hb,hh]
 | succ k ih=>
   have hi:i<L:=by omega
   have hm:=H.marker i hi
   have hf:=H.flag i hi t
   have hs:=H.symbol i hi t
   have hmarker:(a (5*i)=1 || a (5*i)=2)=true:=by
     rw[hm]
     split <;> decide
   simp only[gatherOne,hmarker,if_true]
   by_cases he:h t=i
   · rw[hf,if_pos he]
     have hn:¬h t<i:=by omega
     simp only[if_neg hn,Option.isSome_none,if_false,hs]
     have hh:h t<i+1:=by omega
     have hnext:=ih (i+1) (by omega)
     rw[if_pos hh] at hnext
     simpa[he] using hnext
   · have hn:¬h t=i:=he
     rw[hf,if_neg hn]
     simp only[show ¬(1:Nat)=2 by decide,if_false,if_true]
     have hnext:=ih (i+1) (by omega)
     by_cases hb:h t<i
     · have hb':h t<i+1:=by omega
       simpa[hb,hb'] using hnext
     · have hb':¬h t<i+1:=by omega
       simpa[hb,hb'] using hnext

theorem gather_exact {L a h v} (H:PackedOK L a h v) (t:Fin 2):
 gatherOne a t L 0 none=some (v t (h t)) := by
 have h:=gather_remaining H t L 0 (by omega)
 simpa using h

-- D1994 seek/flag scans five-cell blocks until exact flagged
-- head, using marker test and physical flag address in that block.
def seekFlag (a:Tape) (t:Fin 2):Nat→Nat→Option Nat
 | 0,_=>none
 | k+1,i=>
   if a (5*i)=1 || a (5*i)=2 then
     if a (pos i t 1)=2 then some (pos i t 1)
     else if a (pos i t 1)=1 then seekFlag a t k (i+1) else none
   else none

theorem seekFlag_exact_aux {L a h v} (H:PackedOK L a h v) (t:Fin 2) (fuel i:Nat)
 (hi:i≤h t) (hf:h t<i+fuel):
 seekFlag a t fuel i=some (pos (h t) t 1) := by
 induction fuel generalizing i with
 | zero=>omega
 | succ k ih=>
   have hil:i<L:=Nat.lt_of_le_of_lt hi (H.live _)
   have hm:=H.marker i hil
   have hf0:=H.flag i hil t
   have hmarker:(a (5*i)=1 || a (5*i)=2)=true:=by rw[hm];split <;> decide
   simp only[seekFlag,hmarker,if_true]
   by_cases he:h t=i
   · rw[hf0,if_pos he]
     simp[he]
   · rw[hf0,if_neg he]
     simp only[show ¬(1:Nat)=2 by decide,if_false,if_true]
     exact ih (i+1) (by omega) (by omega)

theorem seekFlag_exact {L a h v} (H:PackedOK L a h v) (t:Fin 2):
 seekFlag a t L 0=some (pos (h t) t 1) :=
 seekFlag_exact_aux H t L 0 (by omega) (by have hh:=H.live t;omega)

-- Actual physical input movement is split in gh and append(1).
-- Clamp original left/right wall BEFORE these two head moves.
def imv (symbol action:Nat):Nat :=
 if (symbol=0 && action=0) || (symbol=3 && action=2) then 1 else action

theorem paired_input_move (F:Bits) (h d:Nat) (hh:h≤F.length+1) (hd:d<3):
 moveHead (moveHead (2*h) (imv (inputSymbol F h) d)) (imv (inputSymbol F h) d)=
 2*moveInput F.length h d := by
 have hd':d=0∨d=1∨d=2:=by omega
 rcases hd' with rfl|rfl|rfl
 · by_cases he:h=0
   · simp[he,imv,inputSymbol,moveInput,moveHead]
   · have hs:inputSymbol F h≠0:=by
       unfold inputSymbol
       rw[if_neg he]
       split
       · cases F.getD (h-1) false <;> decide
       · decide
     simp[imv,hs,moveHead,moveInput]
     omega
 · simp[imv,moveHead,moveInput,Nat.min_eq_right hh]
 · by_cases he:h=F.length+1
   · have hs:inputSymbol F h=3:=by unfold inputSymbol;rw[if_neg (by omega:h≠0),if_neg (by omega:¬h≤F.length)]
     subst h
     simp[imv,hs,moveHead,moveInput]
   · have hs:inputSymbol F h≠3:=by
       unfold inputSymbol
       split
       · decide
       · rw[if_pos (by omega:h≤F.length)]
         cases F.getD (h-1) false <;> decide
     simp[imv,hs,moveHead,moveInput]
     omega

-- Exact virtual scratch projection of historical Native.Config.
def vHeads (c:Config):Heads:=fun t=>c.workHeads.getD t.val 0
def vStores (c:Config):Stores:=fun t=>valTape (c.workCells.getD t.val [])

def directRead (c:Config) (j:Nat):Nat:=
 (c.workCells.getD j []).getD (c.workHeads.getD j 0) 0

def gatheredRule (C:Code) (F:Bits) (c:Config) (a:Tape) (L:Nat):Row:=
 C.rows.getD (rowIndex .decision c.state (inputSymbol F c.inputHead)
  [(gatherOne a ⟨0,by decide⟩ L 0 none).getD 0,(gatherOne a ⟨1,by decide⟩ L 0 none).getD 0,
   directRead c 2,directRead c 3,directRead c 4]) (defaultRow C.q)

theorem gatheredRule_actual (C:Code) (F:Bits) (c:Config) (a:Tape) (L:Nat)
 (H:PackedOK L a (vHeads c) (vStores c)):
 gatheredRule C F c a L=actualRule .decision C F c := by
 unfold gatheredRule
 rw[gather_exact H ⟨0,by decide⟩,gather_exact H ⟨1,by decide⟩]
 rfl

-- Actual historical list set/read correspondence under a paid index.
theorem getD_set_all (xs:List Nat) (j v:Nat) (hj:j<xs.length):
 ∀ i,(xs.set j v).getD i 0=if i=j then v else xs.getD i 0 := by
 induction xs generalizing j with
 | nil=>simp at hj
 | cons a as ih=>
   cases j with
   | zero=>intro i;cases i <;> simp
   | succ j=>
     have hj':j<as.length:=by simpa using hj
     intro i
     cases i with
     | zero=>simp
     | succ i=>
       change (as.set j v).getD i 0=(if i+1=j+1 then v else as.getD i 0)
       rw[ih j hj' i]
       simp

theorem valTape_set (xs:List Nat) (j v:Nat) (hj:j<xs.length):
 valTape (xs.set j v)=cellSet (valTape xs) j v := by
 funext i
 exact getD_set_all xs j v hj i

def targetWrite (r:Row):Fin 2→Nat:=fun t=>r.actions.getD t.val 0
def targetMove (r:Row):Fin 2→Nat:=fun t=>r.actions.getD (6+t.val) 1

theorem vHeads_apply (F:Bits) (c:Config) (r:Row):
 vHeads (applyRow .decision F c r)=fun t=>moveHead (vHeads c t) (targetMove r t) := by
 funext t
 have ht:t.val=0∨t.val=1:=by have hh:=t.isLt;omega
 rcases ht with he|he <;> simp[vHeads,targetMove,applyRow,tapes,he] <;> rfl

theorem vStores_apply (F:Bits) (c:Config) (r:Row)
 (hp:∀ t:Fin 2,vHeads c t<(c.workCells.getD t.val []).length):
 vStores (applyRow .decision F c r)=fun t=>cellSet (vStores c t) (vHeads c t) (targetWrite r t) := by
 funext t
 have h:=valTape_set (c.workCells.getD t.val []) (vHeads c t) (targetWrite r t) (hp t)
 have ht:t.val=0∨t.val=1:=by have hh:=t.isLt;omega
 rcases ht with he|he <;> simpa[vStores,applyRow,tapes,he,vHeads,targetWrite] using h

-- Whole actual virtual packed portion under the real historical
-- selected row; direct virtual tapes and input tracked separately.
theorem native_packed_step (C:Code) (F:Bits) (c:Config) (a:Tape) (L:Nat)
 (hl:c.state<C.q) (H:PackedOK L a (vHeads c) (vStores c))
 (hp:∀ t:Fin 2,vHeads c t<(c.workCells.getD t.val []).length)
 (hd:∀ t:Fin 2,targetMove (actualRule .decision C F c) t<3):
 let r:=gatheredRule C F c a L
 let b:=(updatePacked a L (vHeads c) (vStores c) (targetWrite r) (targetMove r)).1
 let next:=step .decision (some C) F c
 PackedOK (L+1) b (vHeads next) (vStores next) := by
 dsimp only
 rw[gatheredRule_actual C F c a L H,step_live_actual _ _ _ hl,vHeads_apply,vStores_apply _ _ _ hp]
 exact updatePacked_actual H _ _ hd

-- Literal physical packed-tape writes, in exact backend order.
-- These addresses are all reached by the proved seek/flag moves; this
-- list is not a substitute native verifier and does not skip chronology.
def appendOps (L:Nat):List (Nat×Nat):=[(5*L,1),(5*L+1,0),(5*L+2,1),(5*L+3,0),(5*L+4,1)]
def flagOps (h:Heads) (t:Fin 2) (j:Nat):List (Nat×Nat):=
 if j=h t then [(pos (h t) t 1,2)] else [(pos (h t) t 1,1),(pos j t 1,2)]
def headOps (h:Heads) (t:Fin 2) (w d:Nat):List (Nat×Nat):=
 (pos (h t) t 0,w)::flagOps h t (moveHead (h t) d)
def allPackedOps (L:Nat) (h:Heads) (w d:Fin 2→Nat):List (Nat×Nat):=
 appendOps L ++ headOps h ⟨0,by decide⟩ (w ⟨0,by decide⟩) (d ⟨0,by decide⟩) ++
 headOps h ⟨1,by decide⟩ (w ⟨1,by decide⟩) (d ⟨1,by decide⟩)

def runWrites (xs:List Nat) (ops:List (Nat×Nat)):List Nat:=ops.foldl (fun z p=>z.set p.1 p.2) xs
def runCellWrites (a:Tape) (ops:List (Nat×Nat)):Tape:=ops.foldl (fun z p=>cellSet z p.1 p.2) a

theorem runWrites_length (xs:List Nat) (ops:List (Nat×Nat)):
 (runWrites xs ops).length=xs.length := by
 induction ops generalizing xs with
 | nil=>rfl
 | cons x xs' ih=>
   change (runWrites (xs.set x.1 x.2) xs').length=xs.length
   rw[ih,List.length_set]

theorem runWrites_exact (xs:List Nat) (ops:List (Nat×Nat)) (hp:∀ p∈ops,p.1<xs.length):
 valTape (runWrites xs ops)=runCellWrites (valTape xs) ops := by
 induction ops generalizing xs with
 | nil=>rfl
 | cons p ps ih=>
   have hh:p.1<xs.length:=hp p (by simp)
   have hp':∀ q∈ps,q.1<(xs.set p.1 p.2).length:=by
     intro q hq
     rw[List.length_set]
     exact hp q (by simp[hq])
   change valTape (runWrites (xs.set p.1 p.2) ps)=runCellWrites (cellSet (valTape xs) p.1 p.2) ps
   rw[ih _ hp',valTape_set _ _ _ hh]

theorem runCell_append (a:Tape) (p q:List (Nat×Nat)):
 runCellWrites a (p++q)=runCellWrites (runCellWrites a p) q := by simp[runCellWrites,List.foldl_append]

theorem flagOps_exact (a:Tape) (h:Heads) (t:Fin 2) (j:Nat):
 runCellWrites a (flagOps h t j)=movePacked a h t j := by
 by_cases he:j=h t <;> simp[flagOps,movePacked,he,runCellWrites]

theorem headOps_exact (a:Tape) (h:Heads) (t:Fin 2) (w d:Nat):
 runCellWrites a (headOps h t w d)=movePacked (writePacked a h t w) h t (moveHead (h t) d) := by
 exact flagOps_exact _ _ _ _

theorem allPackedOps_exact (a:Tape) (L:Nat) (h:Heads) (v:Stores) (w d:Fin 2→Nat):
 runCellWrites a (allPackedOps L h w d)=(updatePacked a L h v w d).1 := by
 simp only[allPackedOps,runCell_append,headOps_exact]
 have he:runCellWrites a (appendOps L)=appendBlank a L:=rfl
 rw[he]
 unfold updatePacked
 have hneq:(⟨1,by decide⟩:Fin 2)≠⟨0,by decide⟩:=by decide
 simp only[writePacked,movePacked,moveV,if_neg hneq]

theorem headOps_paid {L:Nat} {h:Heads} (hl:∀ t,h t<L) (t:Fin 2) (w d:Nat) (hd:d<3):
 ∀ p∈headOps h t w d,p.1<5*(L+1) := by
 intro p hp
 have hold:=pos_inside (h t) (L+1) 0 t (by have :=hl t;omega) (by decide)
 have hflag:=pos_inside (h t) (L+1) 1 t (by have :=hl t;omega) (by decide)
 have hnew:=pos_inside (moveHead (h t) d) (L+1) 1 t (move_inside_new _ _ _ (hl t) hd) (by decide)
 unfold headOps at hp
 rcases List.mem_cons.mp hp with rfl|hp
 · exact hold
 · unfold flagOps at hp
   split at hp
   · simp at hp;subst p;exact hflag
   · simp at hp
     rcases hp with rfl|rfl
     · exact hflag
     · exact hnew

theorem allPackedOps_paid {L:Nat} {h:Heads} (hl:∀ t,h t<L) (w d:Fin 2→Nat) (hd:∀ t,d t<3):
 ∀ p∈allPackedOps L h w d,p.1<5*(L+1) := by
 intro p hp
 unfold allPackedOps at hp
 rcases List.mem_append.mp hp with hp|hp
 · rcases List.mem_append.mp hp with hp|hp
   · simp[appendOps] at hp
     rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
   · exact headOps_paid hl _ _ _ (hd _) _ hp
 · exact headOps_paid hl _ _ _ (hd _) _ hp

-- Now the physical packed data are genuine bounded historical cell
-- lists, not only a function-level representation.
theorem native_packed_list_step (C:Code) (F:Bits) (c:Config) (xs:List Nat) (L:Nat)
 (hl:c.state<C.q) (H:PackedOK L (valTape xs) (vHeads c) (vStores c))
 (hpaid:5*(L+1)≤xs.length)
 (hp:∀ t:Fin 2,vHeads c t<(c.workCells.getD t.val []).length)
 (hd:∀ t:Fin 2,targetMove (actualRule .decision C F c) t<3):
 let r:=gatheredRule C F c (valTape xs) L
 let ys:=runWrites xs (allPackedOps L (vHeads c) (targetWrite r) (targetMove r))
 let next:=step .decision (some C) F c
 ys.length=xs.length ∧ PackedOK (L+1) (valTape ys) (vHeads next) (vStores next) := by
 dsimp only
 have h:=native_packed_step C F c (valTape xs) L hl H hp hd
 dsimp only at h
 refine ⟨runWrites_length _ _,?_⟩
 have hfit:∀ p∈allPackedOps L (vHeads c) (targetWrite (gatheredRule C F c (valTape xs) L))
    (targetMove (gatheredRule C F c (valTape xs) L)),p.1<xs.length:=by
   intro p hx
   have hh:=allPackedOps_paid H.live (targetWrite (gatheredRule C F c (valTape xs) L))
      (targetMove (gatheredRule C F c (valTape xs) L)) (by rw[gatheredRule_actual _ _ _ _ _ H];exact hd) p hx
   omega
 rw[runWrites_exact _ _ hfit,allPackedOps_exact _ _ _ (vStores c)]
 exact h

-- Physical backend configuration with actual paired input on tape0,
-- actual packed tape on tape1, direct old target tapes2..4.
def phyCfg (s host pair ph:Nat) (wire packed:List Nat) (c:Config):Config :=
 ⟨s,host,[pair,ph,c.workHeads.getD 2 0,c.workHeads.getD 3 0,c.workHeads.getD 4 0],
  [wire,packed,c.workCells.getD 2 [],c.workCells.getD 3 [],c.workCells.getD 4 []],[]⟩

-- Actual gh final row writes first append marker and updates
-- direct target tapes, moving the virtual input first half-step.
def ghRow (d pair im:Nat) (wire:List Nat) (r:Row):Row :=
 ⟨d,[wire.getD pair 0,1,r.actions.getD 2 0,r.actions.getD 3 0,r.actions.getD 4 0,
      1,im,2,r.actions.getD 8 1,r.actions.getD 9 1,r.actions.getD 10 1]⟩

theorem gh_direct_apply (hostF K:Bits) (s host pair ph d im:Nat) (wire packed:List Nat) (c:Config) (r:Row)
 (hh:host≤hostF.length+1):
 applyRow .decision hostF (phyCfg s host pair ph wire packed c) (ghRow d pair im wire r)=
 phyCfg d host (moveHead pair im) (ph+1) wire (packed.set ph 1) (applyRow .decision K c r) := by
 change phyCfg d (moveInput hostF.length host 1) (moveHead pair im) (moveHead ph 2)
   (wire.set pair (wire.getD pair 0)) (packed.set ph 1) (applyRow .decision K c r)=_
 rw[input_stay _ _ hh,set_self_getD]
 simp[moveHead]

-- Exact other backend physical tape1 row: append, write, moveflag,
-- markdest, seek/rew/mv (write same trit), preserve direct tapes.
def laneRow (d pair ph w m im:Nat) (wire:List Nat) (c:Config):Row :=
 ⟨d,[wire.getD pair 0,w,directRead c 2,directRead c 3,directRead c 4,
   1,im,m,1,1,1]⟩

theorem lane_apply (hostF:Bits) (s host pair ph d w m im:Nat) (wire packed:List Nat) (c:Config)
 (hh:host≤hostF.length+1):
 applyRow .decision hostF (phyCfg s host pair ph wire packed c) (laneRow d pair ph w m im wire c)=
 phyCfg d host (moveHead pair im) (moveHead ph m) wire (packed.set ph w) c := by
 unfold applyRow laneRow phyCfg
 simp only[tapes,List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.getD_cons_zero,List.getD_cons_succ,appendAction]
 -- Explicit preservation of the direct old virtual cells.
 simp[directRead,input_stay _ _ hh,moveHead,set_self_getD]
 exact ⟨set_self_getD _ _,set_self_getD _ _,set_self_getD _ _,set_self_getD _ _⟩

-- Actual two-stage physical input move across gh plus append(1).
theorem gh_then_append_input (hostF K:Bits) (s host ph d e:Nat) (wire packed:List Nat)
 (c:Config) (r:Row) (hh:host≤hostF.length+1)
 (hi:c.inputHead≤K.length+1) (hd:r.actions.getD 5 1<3):
 let pair:=2*c.inputHead
 let im:=imv (inputSymbol K c.inputHead) (r.actions.getD 5 1)
 let next:=applyRow .decision K c r
 applyRow .decision hostF
   (applyRow .decision hostF (phyCfg s host pair ph wire packed c) (ghRow d pair im wire r))
   (laneRow e (moveHead pair im) (ph+1) 0 2 im wire next)=
 phyCfg e host (2*next.inputHead) (ph+2) wire ((packed.set ph 1).set (ph+1) 0) next := by
 dsimp only
 rw[gh_direct_apply hostF K s host (2*c.inputHead) ph d _ wire packed c r hh,lane_apply _ _ _ _ _ _ _ _ _ _ _ _ hh]
 have h:=paired_input_move K c.inputHead (r.actions.getD 5 1) hi hd
 rw[h]
 rfl

-- Safe upper bound for all actual D1994 macrostep head walks: gather
-- five per block, append five, rewinds across ≤L+1 blocks and two
-- seeks (≤7 per block), constant head symbol/flag writes and moves.
-- This is arithmetic for the explicit scan plan, not a new full
-- literal transition table chronology theorem.
theorem macro_cost_bound (L h0 h1 j0 j1:Nat) (hh0:h0<L) (hh1:h1<L) (hj0:j0<L+1) (hj1:j1<L+1):
 2+5*L+1+4+4+6*L+1+
   (7*h0+16+6*j0+1)+(7*h1+16+6*j1+1)≤60*(L+2) := by omega

-- Actual repeated mvstate tape1 rows: every step reads and writes
-- back the current packed trit. The other four physical tapes and
-- input head remain unchanged. State labels are returned by code map.
def walkHead : Nat→Nat→Nat→Nat
 | 0,h,_=>h
 | n+1,h,d=>walkHead n (moveHead h d) d

theorem walk_right (n h:Nat):walkHead n h 2=h+n := by
 induction n generalizing h with
 | zero=>simp[walkHead]
 | succ n ih=>simp only[walkHead,ih,moveHead];omega

theorem walk_left (n h:Nat):walkHead n h 0=h-n := by
 induction n generalizing h with
 | zero=>simp[walkHead]
 | succ n ih=>simp only[walkHead,ih,moveHead];omega

-- The D1994 exact mv offsets: gather five cells, seek flag 2+2t,
-- miss advances five minus that offset; hit steps left to symbol,
-- then right to flag. On a real move of a virtual head, five
-- physical steps reach the next/previous block's corresponding flag.
theorem seek_head_offset (i:Nat) (t:Fin 2):
 walkHead (2+2*t.val) (5*i) 2=pos i t 1 := by rw[walk_right];unfold pos;omega

theorem seek_miss_offset (i:Nat) (t:Fin 2):
 walkHead (5-(2+2*t.val)) (pos i t 1) 2=5*(i+1) := by
 have ht:=t.isLt
 rw[walk_right]
 unfold pos
 omega

theorem flag_to_symbol (i:Nat) (t:Fin 2):moveHead (pos i t 1) 0=pos i t 0 := by unfold pos moveHead;omega

theorem symbol_to_flag (i:Nat) (t:Fin 2):moveHead (pos i t 0) 2=pos i t 1 := by unfold pos moveHead;omega

theorem moveflag_right_five (i:Nat) (t:Fin 2):
 walkHead 5 (pos i t 1) 2=pos (moveHead i 2) t 1 := by rw[walk_right];unfold pos moveHead;omega

theorem moveflag_left_five (i:Nat) (hi:0<i) (t:Fin 2):
 walkHead 5 (pos i t 1) 0=pos (moveHead i 0) t 1 := by rw[walk_left];unfold pos moveHead;omega

theorem rewind_packed_origin (i:Nat) (t:Fin 2):
 walkHead (5*i+(2+2*t.val)) (pos i t 1) 0=0 := by rw[walk_left];unfold pos;omega

#print axioms walk_right
#print axioms walk_left
#print axioms seek_head_offset
#print axioms seek_miss_offset
#print axioms flag_to_symbol
#print axioms symbol_to_flag
#print axioms moveflag_right_five
#print axioms moveflag_left_five
#print axioms rewind_packed_origin
#print axioms gh_direct_apply
#print axioms lane_apply
#print axioms gh_then_append_input
#print axioms macro_cost_bound
#print axioms runWrites_length
#print axioms runWrites_exact
#print axioms flagOps_exact
#print axioms headOps_exact
#print axioms allPackedOps_exact
#print axioms headOps_paid
#print axioms allPackedOps_paid
#print axioms native_packed_list_step
#print axioms gather_remaining
#print axioms gather_exact
#print axioms seekFlag_exact
#print axioms paired_input_move
#print axioms gatheredRule_actual
#print axioms valTape_set
#print axioms vHeads_apply
#print axioms vStores_apply
#print axioms native_packed_step
#print axioms pos_inj
#print axioms pos_inside
#print axioms marker_ne
#print axioms writePacked_ok
#print axioms movePacked_ok
#print axioms appendBlank_ok
#print axioms move_inside_new
#print axioms moveflag_branch
#print axioms updatePacked_actual
end ATG.G2164
