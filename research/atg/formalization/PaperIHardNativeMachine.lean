import PaperIIIInterpreterCode
import GuardedPrefixTruthTable
import PaperII

/-! Paper I Rev941, Section "A missing native path refutes the bridge".
Real native search table: finite heap-indexed short-input trie, separate
hardwired answer emission records, then layered product-state path.
No computational hardness premise is built into the table. -/
namespace PaperI.HardNative
open PaperI.Native ATGPaperIIIModNative ATGPaperIIIInterpreterCode
open PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

structure Layout where
  q : Nat
  h : Nat
  N : Nat
  k : Nat
  next : Nat→Nat→Nat
  answer : Nat→Option Bits

def trieEnd (L : Layout) := 2^(L.h+1)
def emitBase (L : Layout) := trieEnd L
def pathBase (L : Layout) := emitBase L+trieEnd L*(L.h+1)
def endLive (L : Layout) := pathBase L+(L.k+1)*L.N

def emitState (L : Layout) (node i : Nat) := emitBase L+node*(L.h+1)+i
def pathState (L : Layout) (layer v : Nat) := pathBase L+layer*L.N+v

structure Fits (L : Layout) : Prop where
  npos : 0<L.N
  fit : endLive L≤L.q
  next_lt : ∀ i<L.k,∀ v<L.N,L.next i v<L.N
  answer_len : ∀ n w,L.answer n=some w→w.length≤L.h

theorem trieEnd_pos (L : Layout) : 1<trieEnd L := by
  unfold trieEnd
  rw [pow_succ]
  have := Nat.pow_pos (by decide : 0<2) (n:=L.h)
  omega

theorem pathBase_ge (L : Layout) : trieEnd L≤pathBase L := by
  simp [pathBase,emitBase]

theorem qpos (L : Layout) (H : Fits L) : 0<L.q := by
  have he:=H.fit
  unfold endLive at he
  have h:=pathBase_ge L
  have hh:=trieEnd_pos L
  omega

theorem trie_live (L : Layout) (H : Fits L) (s : Nat) (hs : s<trieEnd L) : s<L.q := by
  have hb:=pathBase_ge L
  have hf:=H.fit
  unfold endLive at hf
  omega

theorem emit_live (L : Layout) (H : Fits L) (node i : Nat) (hn : node<trieEnd L) (hi : i≤L.h) :
    emitState L node i<pathBase L ∧ emitState L node i<L.q := by
  have hmul := Nat.mul_le_mul_right (L.h+1) (show node+1≤trieEnd L by omega)
  rw [Nat.add_mul,Nat.one_mul] at hmul
  have hf:=H.fit
  unfold endLive pathBase at hf
  unfold emitState pathBase
  omega

theorem path_live (L : Layout) (H : Fits L) (j v : Nat) (hj : j≤L.k) (hv : v<L.N) :
    pathState L j v<endLive L ∧ pathState L j v<L.q := by
  have hmul := Nat.mul_le_mul_right L.N (show j+1≤L.k+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at hmul
  have hf:=H.fit
  unfold pathState endLive at *
  omega

/-- Three fields actually used; all work tapes remain blank/stationary. -/
structure Plan where
  dest : Nat
  inputMove : Nat
  append : Nat

def idleReject (L : Layout) : Plan := ⟨L.q+1,1,0⟩

def plan (L : Layout) (s i : Nat) : Plan :=
  if s=0 then ⟨1,2,0⟩ else
  if s<trieEnd L then
    if i=3 then
      match L.answer s with
      | none=>idleReject L
      | some _=>⟨emitState L s 0,1,0⟩
    else if i=1 ∨ i=2 then
      if s<2^L.h then ⟨2*s+(i-1),2,0⟩
      else ⟨pathState L 0 0,1,0⟩
    else idleReject L
  else if s<pathBase L then
    let node:=(s-emitBase L)/(L.h+1)
    let j:=(s-emitBase L)%(L.h+1)
    match L.answer node with
    | none=>idleReject L
    | some w=>if j<w.length then ⟨emitState L node (j+1),1,if w.getD j false then 2 else 1⟩
              else ⟨L.q,1,0⟩
  else if s<endLive L then
    let layer := (s-pathBase L)/L.N
    let v := (s-pathBase L)%L.N
    if layer<L.k then ⟨pathState L (layer+1) (L.next layer v),1,0⟩ else idleReject L
  else idleReject L

/-- Total legal row, with out-of-budget plans falling back to rejecting;
the exact reachable cases below prove the clamp is never used there. -/
def row (L : Layout) (s i : Nat) : Row :=
  let p:=plan L s i
  ⟨min p.dest (L.q+1),[0,0,min p.inputMove 2,1,1,min p.append 2]⟩

def rows (L : Layout) : List Row :=
  (List.range (L.q*36)).map fun j=>row L (j/36) (j/9%4)
def code (L : Layout) : Code := ⟨L.q,rows L⟩
def marked (L : Layout) : Bits :=
  mark (List.replicate L.q true++false::(rows L).flatMap (rowWord L.q))

theorem row_legal (L : Layout) (s i : Nat) : rowOK .search L.q (row L s i)=true := by
  apply (rowOK_iff .search L.q _).mpr
  simp only [row,fields,List.length_cons,List.length_nil,List.mem_cons,List.not_mem_nil,or_false]
  refine ⟨min_le_right _ _,trivial,?_⟩
  intro a ha
  rcases ha with h|h|h|h|h|h <;> subst a
  all_goals omega

theorem marked_valid (L : Layout) (H : Fits L) : parseMarked .search (marked L)=some (code L) := by
  apply fixed_table_valid _ _ (qpos L H)
  · simp [rows,search_scans]
  · intro r hr
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hr
    exact row_legal L _ _

theorem marked_length (L : Layout) : (marked L).length=L.q+1+L.q*36*rowWidth .search L.q+1 := by
  have h : ∀ r∈rows L,rowOK .search L.q r=true := by
    intro r hr;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hr;exact row_legal L _ _
  simp only [marked,mark,List.length_append,List.length_replicate,List.length_cons,List.length_nil,body_length _ _ h]
  rw [show (rows L).length=L.q*36 by simp [rows]]
  omega

theorem row_lookup (L : Layout) (s i a b : Nat) (hs : s<L.q) (hi : i<4) (ha : a<3) (hb : b<3) :
    (rows L).getD (36*s+9*i+3*a+b) (defaultRow L.q)=row L s i := by
  have h : 36*s+9*i+3*a+b<L.q*36 := by omega
  have h1 : (36*s+9*i+3*a+b)/36=s := by omega
  have h2 : (36*s+9*i+3*a+b)/9%4=i := by omega
  simp [rows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h,h1,h2]

def cfg (T s hd : Nat) (out : Bits) : Config :=
  ⟨s,hd,[0,0],[List.replicate (T+1) 0,List.replicate (T+1) 0],out⟩

theorem cfg_scan (T s hd : Nat) (out : Bits) : scannedWork .search (cfg T s hd out)=[0,0] := by rfl

theorem cfg_initial (L : Layout) (H : Fits L) (T : Nat) :
    initial .search (some (code L)) T=cfg T 0 0 [] := by
  have hi := legal_initial_live (T:=T) (marked_valid L H)
  have hh := origin_initial .search (some (code L)) T
  cases he : initial .search (some (code L)) T with
  | mk s hd hs ws out =>
    rw [he] at hi hh
    obtain ⟨h1,h2,h3,h4⟩:=hh
    dsimp only at hi h1 h2 h3 h4
    subst s;subst hd;subst hs;subst ws;subst out;rfl

theorem cfg_apply (F : Bits) (T s hd dest mi a : Nat) (out : Bits) :
    applyRow .search F (cfg T s hd out) ⟨dest,[0,0,mi,1,1,a]⟩=
      cfg T dest (moveInput F.length hd mi) (out++appendAction .search a) := by
  change Config.mk dest (moveInput F.length hd mi) [moveHead 0 1,moveHead 0 1]
    [(List.replicate (T+1) 0).set 0 0,(List.replicate (T+1) 0).set 0 0]
    (out++appendAction .search a)=_
  rw [zero_tape_set]
  rfl

theorem cfg_step (L : Layout) (F : Bits) (T s hd : Nat) (out : Bits)
    (hs : s<L.q) (p : Plan) (hp : plan L s (inputSymbol F hd)=p)
    (hdest : p.dest≤L.q+1) (hmi : p.inputMove≤2) (ha : p.append≤2) :
    step .search (some (code L)) F (cfg T s hd out)=
      cfg T p.dest (moveInput F.length hd p.inputMove) (out++appendAction .search p.append) := by
  have hstate : (cfg T s hd out).state<(code L).q := hs
  simp only [step,hstate,if_true]
  unfold actualRule
  rw [cfg_scan]
  have hidx : rowIndex .search s (inputSymbol F hd) [0,0]=36*s+9*inputSymbol F hd+3*0+0 := by
    unfold rowIndex scanCode;rw [search_scans];simp;omega
  change applyRow .search F (cfg T s hd out) ((rows L).getD (rowIndex .search s (inputSymbol F hd) [0,0]) (defaultRow L.q))=_
  rw [hidx,row_lookup _ _ _ _ _ hs (inputSymbol_bound _ _) (by decide) (by decide)]
  simp only [row,hp,min_eq_left hdest,min_eq_left hmi,min_eq_left ha]
  exact cfg_apply _ _ _ _ _ _ _ _

theorem emit_decode (L : Layout) (node j : Nat) (hj : j<L.h+1) :
    (emitState L node j-emitBase L)/(L.h+1)=node ∧
    (emitState L node j-emitBase L)%(L.h+1)=j := by
  unfold emitState
  rw [show emitBase L+node*(L.h+1)+j-emitBase L=node*(L.h+1)+j by omega]
  rw [Nat.mul_comm node (L.h+1),Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  exact ⟨rfl,rfl⟩

theorem path_decode (L : Layout) (j v : Nat) (hv : v<L.N) :
    (pathState L j v-pathBase L)/L.N=j ∧ (pathState L j v-pathBase L)%L.N=v := by
  unfold pathState
  rw [show pathBase L+j*L.N+v-pathBase L=j*L.N+v by omega]
  rw [Nat.mul_comm j L.N,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hv,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hv]
  exact ⟨rfl,rfl⟩

#print axioms trieEnd_pos
#print axioms pathBase_ge
#print axioms qpos
#print axioms trie_live
#print axioms emit_live
#print axioms path_live
#print axioms row_legal
#print axioms marked_valid
#print axioms marked_length
#print axioms row_lookup
#print axioms cfg_scan
#print axioms cfg_initial
#print axioms cfg_apply
#print axioms cfg_step
#print axioms emit_decode
#print axioms path_decode
end
end PaperI.HardNative
