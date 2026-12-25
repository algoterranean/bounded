import PaperIISourceModel
/-! Actual finite-state postcomposition of every legal two-work native
source Routine. Same source transitions and work tapes; only append
action and finite control change. One real final flush step. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceOutputTransform
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer ATG.PaperII.SourceModel
abbrev Bits := PaperI.Native.Bits

structure Filter where
  r : Nat
  next : Nat→Nat→Nat
  emit : Nat→Nat→Nat
  flush : Nat→Nat
  pos : 0<r
  next_lt : ∀ p a,p<r→a<3→next p a<r
  emit_lt : ∀ p a,p<r→a<3→emit p a<3
  flush_lt : ∀ p,p<r→flush p<3
  silent_next : ∀ p,next p 0=p
  silent_emit : ∀ p,emit p 0=0

def acc (D : Filter) (v : Nat×Bits) (b : Bool) : Nat×Bits :=
  let a:=if b then 2 else 1
  (D.next v.1 a,v.2++appendAction .search (D.emit v.1 a))
def scan (D : Filter) (w : Bits) := w.foldl (acc D) (0,[])
def finish (D : Filter) (w : Bits) :=
  (scan D w).2++appendAction .search (D.flush (scan D w).1)

theorem acc_bound (D : Filter) (v : Nat×Bits) (b : Bool) (hv:v.1<D.r) :
    (acc D v b).1<D.r := by cases b <;> exact D.next_lt _ _ hv (by decide)

theorem fold_bound (D : Filter) (w : Bits) (v : Nat×Bits) (hv:v.1<D.r) :
    (w.foldl (acc D) v).1<D.r := by
  induction w generalizing v with
  | nil=>exact hv
  | cons b w ih=>exact ih _ (acc_bound D v b hv)

theorem scan_bound (D : Filter) (w : Bits) : (scan D w).1<D.r :=
  fold_bound D w _ D.pos

theorem scan_append (D : Filter) (w : Bits) (a : Nat) (ha:a<3) :
    scan D (w++appendAction .search a)=
      (D.next (scan D w).1 a,(scan D w).2++appendAction .search (D.emit (scan D w).1 a)) := by
  have he:a=0∨a=1∨a=2:=by omega
  rcases he with rfl|rfl|rfl <;>
    simp [scan,appendAction,List.foldl_append,acc,D.silent_next,D.silent_emit]

def q (D : Filter) (C : Code) := (C.q+1)*D.r
def st (D : Filter) (C : Code) (s p : Nat) := min s C.q*D.r+p

def mapRow (D : Filter) (C : Code) (p : Nat) (r : Row) : Row :=
  ⟨st D C r.dest (D.next p (r.actions.getD 5 0)),
    [r.actions.getD 0 0,r.actions.getD 1 0,r.actions.getD 2 1,
      r.actions.getD 3 1,r.actions.getD 4 1,D.emit p (r.actions.getD 5 0)]⟩

def flushRow (D : Filter) (C : Code) (p off : Nat) : Row :=
  ⟨q D C,[off%9/3,off%3,1,1,1,D.flush p]⟩

def row (D : Filter) (C : Code) (s p off : Nat) : Row :=
  if s<C.q then mapRow D C p (C.rows.getD (s*36+off) (defaultRow C.q))
  else flushRow D C p off

def code (D : Filter) (C : Code) : Code :=
  ⟨q D C,(List.range (q D C*36)).map (fun j=>row D C (j/36/D.r) (j/36%D.r) (j%36))⟩

theorem st_bound (D : Filter) (C : Code) (s p : Nat) (hp:p<D.r) :
    st D C s p<q D C := by
  have hh:=Nat.mul_le_mul_right D.r (Nat.min_le_right s C.q)
  unfold st q
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem st_decode (D : Filter) (C : Code) (s p : Nat) (hp:p<D.r) :
    st D C s p / D.r=min s C.q ∧ st D C s p % D.r=p := by
  unfold st
  rw [Nat.mul_comm (min s C.q),Nat.mul_add_div D.pos,Nat.div_eq_of_lt hp,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hp]
  exact ⟨rfl,rfl⟩

theorem row_legal (D : Filter) (C : Code) (s p off : Nat)
    (hc:Legal .search C) (hp:p<D.r) (ho:off<36) :
    rowOK .search (q D C) (row D C s p off)=true := by
  apply (rowOK_iff _ _ _).mpr
  unfold row
  split
  · rename_i hs
    let r:=C.rows.getD (s*36+off) (defaultRow C.q)
    have hr:r∈C.rows:=getD_mem (by rw [hc.2.1,search_scans];omega)
    obtain ⟨_,_,ha⟩:=(rowOK_iff _ _ _).mp (hc.2.2 _ hr)
    have h0 (j : Nat):r.actions.getD j 0<3:=valid_getD ha j 0 (by decide)
    have h1 (j : Nat):r.actions.getD j 1<3:=valid_getD ha j 1 (by decide)
    have hn:=D.next_lt _ _ hp (h0 5)
    have he:=D.emit_lt _ _ hp (h0 5)
    refine ⟨Nat.le_trans (Nat.le_of_lt (st_bound D C _ _ hn)) (Nat.le_succ _),rfl,?_⟩
    intro v hv
    simp only [mapRow,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0 _
    · exact h0 _
    · exact h1 _
    · exact h1 _
    · exact h1 _
    · exact he
  · have he:=D.flush_lt p hp
    have h3:off%3<3:=Nat.mod_lt _ (by decide)
    have h9:off%9/3<3:=by have hh:=Nat.mod_lt off (by decide:0<9);omega
    refine ⟨Nat.le_succ _,rfl,?_⟩
    intro v hv
    simp only [flushRow,List.mem_cons,List.not_mem_nil,or_false] at hv
    omega

theorem code_legal (D : Filter) (C : Code) (hc:Legal .search C) :
    Legal .search (code D C) := by
  refine ⟨Nat.mul_pos (by omega) D.pos,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  exact row_legal D C _ _ _ hc (Nat.mod_lt _ D.pos) (Nat.mod_lt _ (by decide))

def embed (D : Filter) (C : Code) (c : Config) : Config :=
  {c with state:=st D C c.state (scan D c.output).1,output:=(scan D c.output).2}

theorem rule_at (D : Filter) (C : Code) (F : Bits) (c : Config)
    (hw:∀ a∈scannedWork .search c,a<3) :
    actualRule .search (code D C) F (embed D C c)=
      row D C (min c.state C.q) (scan D c.output).1
        (scanCode (inputSymbol F c.inputHead) (scannedWork .search c)) := by
  let off:=scanCode (inputSymbol F c.inputHead) (scannedWork .search c)
  have ho:off<36:=by
    have hh:=scanCode_bound (inputSymbol F c.inputHead) (scannedWork .search c) hw
    have hl:(scannedWork .search c).length=2:=by simp [scannedWork,tapes]
    rw [hl] at hh
    have hu:=inputSymbol_bound F c.inputHead
    change off<(inputSymbol F c.inputHead+1)*9 at hh
    omega
  let p:=(scan D c.output).1
  have hp:=scan_bound D c.output
  let s:=st D C c.state p
  have hs:s<q D C:=st_bound D C _ _ hp
  let j:=s*36+off
  have hj:j<q D C*36:=by dsimp [j];omega
  have hd:j/36=s:=by dsimp [j];omega
  have hm:j%36=off:=by dsimp [j];omega
  have hdec:=st_decode D C c.state p hp
  unfold actualRule code
  change ((List.range (q D C*36)).map (fun j=>row D C (j/36/D.r) (j/36%D.r) (j%36))).getD j _=_
  simp [List.getD_eq_getElem?_getD,List.getElem?_range hj,hd,hm,s,hdec.1,hdec.2,p,off]

theorem live_step (D : Filter) (C : Code) (F : Bits) (c : Config)
    (hc:Legal .search C) (hl:c.state<C.q) (hw:∀ a∈scannedWork .search c,a<3) :
    step .search (some (code D C)) F (embed D C c)=embed D C (step .search (some C) F c) := by
  have hp:=scan_bound D c.output
  have hs: (embed D C c).state<(code D C).q:=st_bound D C _ _ hp
  have hrow:=rule_at D C F c hw
  rw [Nat.min_eq_left (Nat.le_of_lt hl),row,if_pos hl] at hrow
  let r:=actualRule .search C F c
  have hr : C.rows.getD (c.state*36+scanCode (inputSymbol F c.inputHead) (scannedWork .search c)) (defaultRow C.q)=r:=rfl
  rw [hr] at hrow
  have hlegal:=actualRule_legal (F:=F) (serialize_exact .search C hc) hl hw
  change r.dest≤C.q+1 ∧ r.actions.length=fields .search ∧ (∀ a∈r.actions,a<3) at hlegal
  have ha:r.actions.getD 5 0<3:=valid_getD hlegal.2.2 5 0 (by decide)
  rw [step,if_pos hs,hrow,step,if_pos hl]
  have hh:=scan_append D c.output (r.actions.getD 5 0) ha
  simp [applyRow,embed,mapRow,tapes,List.range_succ,r]
  simp only [r,List.getD_eq_getElem?_getD] at hh
  rw [hh]
  exact ⟨rfl,rfl⟩

theorem flush_step (D : Filter) (C : Code) (F : Bits) (c : Config)
    (hl:C.q≤c.state) (hw:∀ a∈scannedWork .search c,a<3) :
    (step .search (some (code D C)) F (embed D C c)).state=(code D C).q ∧
    (step .search (some (code D C)) F (embed D C c)).output=finish D c.output := by
  have hs : (embed D C c).state<(code D C).q:=st_bound D C _ _ (scan_bound D c.output)
  rw [step,if_pos hs,rule_at D C F c hw,Nat.min_eq_right hl,row,if_neg (by omega)]
  simp [applyRow,flushRow,code,embed,finish,tapes]

#print axioms scan_bound
#print axioms scan_append
#print axioms st_bound
#print axioms st_decode
#print axioms row_legal
#print axioms code_legal
#print axioms rule_at
#print axioms live_step
#print axioms flush_step
end ATG.PaperII.SourceOutputTransform
