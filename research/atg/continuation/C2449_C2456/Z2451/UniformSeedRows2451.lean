import PrefixHistory
import PaperIIControllerRepOn
import PaperIIPCMPermitTableFull
import PaperIIPCMTraceDimArithmetic
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
namespace ATG.PaperII.BatchPrefixRuntime
open PaperI.Native Loader PCMKernelClosure PCMWordCompFull PCMRecordFields
open ControllerRepOn ControllerWordOps ControllerUnaryDivision
open CanonicalClockNative (U)
open ConePack PCMPermitTableAlgebra PCMTraceDims PCMRecordHeadStep
open FixedInput (Q)
set_option linter.unusedVariables false
noncomputable section

abbrev Addr:=Nat×Nat
def enc (v:Addr):Word:=pairRaw (U v.2) (U v.1)
abbrev N (D:Addr→Prop)(f:Addr→Nat):Prop:=NR enc D f
abbrev Wd (D:Addr→Prop)(f:Addr→Word):Prop:=WR enc D f

variable {D:Addr→Prop}
theorem n_if_same {f g:Addr→Nat}{p:Addr→Prop}[DecidablePred p]
    (hp:BR enc D (fun x=>decide (p x)))(hf:N D f)(hg:N D g):
    N D (fun x=>if p x then f x else g x) :=
  nr_if hp (nr_mono hf (fun _ hx=>hx.1)) (nr_mono hg (fun _ hx=>hx.1))

theorem n_m : N D Prod.fst := ⟨right,PCMRight.right_rep,fun x hx=>right_pair _ _⟩
theorem n_j : N D Prod.snd := ⟨left,PCMLeft.left_rep,fun x hx=>left_pair _ _⟩

theorem n_divv {f g : Addr→Nat} (hf:N D f) (hg:N D g)
    (hp:∀ x,D x→0<g x) : N D (fun x=>f x/g x) := by
  refine wr_congr (wr_comp (wr_pair hf hg) quotient quotient_rep) ?_
  exact fun x hx=>quotient_exact _ _ (hp x hx)

theorem n_modv {f g : Addr→Nat} (hf:N D f) (hg:N D g)
    (hp:∀ x,D x→0<g x) : N D (fun x=>f x%g x) := by
  refine wr_congr (wr_comp (wr_pair hf hg) remainder remainder_rep) ?_
  exact fun x hx=>remainder_exact _ _ (hp x hx)

def seed (v:Addr):Bits:=U v.1
def phase (v:Addr):Nat:=v.2/972
def inp (v:Addr):Nat:=v.2%972/243
def off (v:Addr):Nat:=v.2%243
def p (v:Addr):Nat:=phase v % W (seed v)
def os (v:Addr):Nat:=phase v / W (seed v)
def live (C:Code)(v:Addr):Prop:=v.2<Q C (seed v)*972

theorem n_W : N D (fun v=>W (seed v)) := by
  exact nr_congr (nr_add n_m (nr_const 2)) (fun v hv=>by simp [W,K,seed,U])
theorem n_K : N D (fun v=>K (seed v)) := by
  exact nr_congr (nr_add n_m (nr_const 1)) (fun v hv=>by simp [K,seed,U])
theorem n_phase:N D phase:=nr_div n_j 972 (by decide)
theorem n_inp:N D inp:=nr_div (nr_mod n_j 972 (by decide)) 243 (by decide)
theorem n_off:N D off:=nr_mod n_j 243 (by decide)
theorem n_p:N D p:=n_modv n_phase n_W (fun v hv=>by simp [W,K])
theorem n_os:N D os:=n_divv n_phase n_W (fun v hv=>by simp [W,K])

theorem n_vsym : N D (fun v=>vsym (seed v) (p v) (inp v)) := by
  have h : N D (fun v=>if p v<K (seed v) then (if p v=0 then 0 else 2) else (if inp v=0 then 1 else inp v)) := n_if_same (nr_lt n_p n_K)
    (n_if_same (nr_eq n_p (nr_const 0)) (nr_const 0) (nr_const 2))
    (n_if_same (nr_eq n_inp (nr_const 0)) (nr_const 1) n_inp)
  refine nr_congr h (fun v hv=>?_ )
  unfold vsym
  split
  · rename_i hp
    by_cases he:p v=0
    · simp [he,inputSymbol]
    · have hl : p v≤(seed v).length:=by unfold K at hp;omega
      have hb : (seed v).getD (p v-1) false=true:=by
        simp [seed,U,List.getD_eq_getElem?_getD,show p v-1<v.1 by simp [seed,U] at hl;omega]
      simp [inputSymbol,he,hl,bitNat]
      exact hb
  · rfl

def addr (v:Addr):Nat:=os v*972+vsym (seed v) (p v) (inp v)*243+off v

theorem n_addr : N D addr := nr_add (nr_add (nr_mul n_os (nr_const 972)) (nr_mul n_vsym (nr_const 243))) n_off

theorem n_sourceDest (C:Code) (hc:Legal .decision C) :
    N (live C) (fun v=>(sourceRow C (seed v) (os v) (p v) (inp v) (off v)).dest) := by
  have hl := hc.2.1
  rw [decision_scans] at hl
  have hd : ∀ v,live C v→addr v<C.rows.length := by
    intro v hv
    have ho:os v<C.q:=by
      unfold os phase live Q at *
      rw [W_eq]
      apply (Nat.div_lt_iff_lt_mul (FixedInput.W_pos _)).mpr
      omega
    have hi:inp v<4:=by unfold inp;have:=Nat.mod_lt v.2 (by decide : 0<972);omega
    have hoff:off v<243:=Nat.mod_lt _ (by decide)
    have hs:=vsym_bound (seed v) (p v) (inp v) hi
    unfold addr; omega
  exact nr_finite n_addr C.rows.length (fun j=>(C.rows.getD j (defaultRow C.q)).dest) hd

theorem n_sourceAct (C:Code) (hc:Legal .decision C) (i d:Nat) :
    N (live C) (fun v=>(sourceRow C (seed v) (os v) (p v) (inp v) (off v)).actions.getD i d) := by
  have hl := hc.2.1
  rw [decision_scans] at hl
  apply nr_finite n_addr C.rows.length (fun j=>(C.rows.getD j (defaultRow C.q)).actions.getD i d)
  intro v hv
  have ho:os v<C.q:=by
    unfold os phase live Q at *
    rw [W_eq]
    apply (Nat.div_lt_iff_lt_mul (FixedInput.W_pos _)).mpr
    omega
  have hi:inp v<4:=by unfold inp;have:=Nat.mod_lt v.2 (by decide : 0<972);omega
  have hoff:off v<243:=Nat.mod_lt _ (by decide)
  have hs:=vsym_bound (seed v) (p v) (inp v) hi
  unfold addr; omega

def src (C:Code)(v:Addr):Row:=sourceRow C (seed v) (os v) (p v) (inp v) (off v)
def mv (C:Code)(v:Addr):Nat:=(src C v).actions.getD 5 1

theorem n_nextMode (C:Code)(hc:Legal .decision C):N (live C) (fun v=>nextMode (seed v) (p v) (inp v) (mv C v)) := by
  have hm:N (live C) (mv C):=n_sourceAct C hc 5 1
  refine nr_congr (n_if_same (nr_lt n_p n_K)
    (nr_min (nr_sub (nr_add n_p hm) (nr_const 1)) n_K)
    (n_if_same (nr_eq n_inp (nr_const 0))
      (n_if_same (nr_eq hm (nr_const 0)) (nr_sub n_K (nr_const 1)) n_K) n_K)) ?_
  intro v hv
  unfold nextMode moveHead
  by_cases hp:p v<K (seed v) <;> by_cases hi:inp v=0 <;> by_cases hm:mv C v=0 <;> simp [hp,hi,hm]

theorem n_nextMove (C:Code)(hc:Legal .decision C):N (live C) (fun v=>nextMove (seed v) (p v) (inp v) (mv C v)) := by
  have hm:N (live C) (mv C):=n_sourceAct C hc 5 1
  refine nr_congr (n_if_same (nr_lt n_p n_K) (nr_const 1)
    (n_if_same (nr_eq n_inp (nr_const 0))
      (n_if_same (nr_eq hm (nr_const 0)) (nr_const 1) hm) hm)) ?_
  intro v hv
  unfold nextMove
  by_cases hp:p v<K (seed v) <;> by_cases hi:inp v=0 <;> by_cases hm:mv C v=0 <;> simp [hp,hi,hm]

theorem n_Q (C:Code):N D (fun v=>Q C (seed v)) := by
  exact nr_congr (nr_mul (nr_const C.q) n_W) (fun v hv=>by rw [W_eq];rfl)

theorem n_dest (C:Code)(hc:Legal .decision C):N (live C) (fun v=>(translate C (seed v) (p v) (inp v) (src C v)).dest) := by
  have hd:N (live C) (fun v=>(src C v).dest):=n_sourceDest C hc
  refine nr_congr (n_if_same (nr_lt hd (nr_const C.q))
    (nr_add (nr_mul hd n_W) (n_nextMode C hc))
    (n_if_same (nr_eq hd (nr_const C.q)) (n_Q C) (nr_add (n_Q C) (nr_const 1)))) ?_
  intro v hv
  simp [translate,FixedInput.state,W_eq,mv]

theorem src_legal (C:Code)(hc:Legal .decision C)(v:Addr)(hv:live C v):
    rowOK .decision C.q (src C v)=true:=by
  apply hc.2.2
  apply source_mem _ _ _ _ _ _ hc
  · unfold os phase live Q at *
    rw [W_eq]
    apply (Nat.div_lt_iff_lt_mul (FixedInput.W_pos _)).mpr
    omega
  · unfold inp;have:=Nat.mod_lt v.2 (by decide : 0<972);omega
  · exact Nat.mod_lt _ (by decide)

theorem n_action (C:Code)(hc:Legal .decision C)(j:Fin 11):
    N (live C) (fun v=>(translate C (seed v) (p v) (inp v) (src C v)).actions.getD j.val 0):=by
  fin_cases j
  · exact n_sourceAct C hc 0 0
  · exact n_sourceAct C hc 1 0
  · exact n_sourceAct C hc 2 0
  · exact n_sourceAct C hc 3 0
  · exact n_sourceAct C hc 4 0
  · exact n_nextMove C hc
  · exact n_sourceAct C hc 6 1
  · exact n_sourceAct C hc 7 1
  · exact n_sourceAct C hc 8 1
  · exact n_sourceAct C hc 9 1
  · exact n_sourceAct C hc 10 1

theorem w_action (C:Code)(hc:Legal .decision C)(j:Fin 11):
    Wd (live C) (fun v=>beBits 2 ((translate C (seed v) (p v) (inp v) (src C v)).actions.getD j.val 0)):=by
  apply wr_binary (n_action C hc j) (nr_const 2)
  intro v hv
  have h:=translate_legal C (seed v) (p v) (inp v) (src C v) (src_legal C hc v hv)
  have ha:((translate C (seed v) (p v) (inp v) (src C v)).actions.getD j.val 0)<3:=
    valid_getD ((rowOK_iff _ _ _).mp h).2.2 _ _ (by decide)
  omega

theorem w_dest (C:Code)(hc:Legal .decision C):
    Wd (live C) (fun v=>beBits (width (Q C (seed v))) (translate C (seed v) (p v) (inp v) (src C v)).dest):=by
  apply wr_binary (n_dest C hc) (nr_width (n_Q C))
  intro v hv
  exact (((rowOK_iff _ _ _).mp (translate_legal C (seed v) (p v) (inp v) (src C v) (src_legal C hc v hv))).1).trans_lt (width_bound _)

theorem w_flatten {D:Addr→Prop}(fs:List (Addr→Word))
    (h:∀ f∈fs,Wd D f):Wd D (fun v=>(fs.map (fun f=>f v)).flatten):=by
  induction fs with
  | nil=>exact wr_const []
  | cons f fs ih=>
    exact wr_append (h f (by simp)) (ih (fun f hf=>h f (List.mem_cons_of_mem _ hf)))

theorem w_row (C:Code)(hc:Legal .decision C):
    Wd (live C) (fun v=>rowBits .decision (Q C (seed v)) (row C (seed v) (phase v) (inp v) (off v))):=by
  let fs:List (Addr→Word):=List.ofFn (fun j:Fin 11=>fun v=>beBits 2 ((translate C (seed v) (p v) (inp v) (src C v)).actions.getD j.val 0))
  have hf:∀ f∈fs,Wd (live C) f:=by
    intro f hh
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hh
    exact w_action C hc j
  refine wr_congr (wr_append (w_dest C hc) (w_flatten fs hf)) ?_
  intro v hv
  have hlist:List.ofFn (fun j:Fin 11=>(translate C (seed v) (p v) (inp v) (src C v)).actions.getD j.val 0)=
    (translate C (seed v) (p v) (inp v) (src C v)).actions:=by rfl
  unfold rowBits blocks row src p os
  simp [fs,translate,actions,p,os,src]

def contextQ (C:Code):WF:=times (num C.q) (plus (unaryOf id) (num 2))
theorem contextQ_rep (C:Code):WRep (contextQ C):=
  times_rep _ _ (num_rep _) (plus_rep _ _ (unaryOf_rep _ PCMIdentity.identity_rep) (num_rep _))
theorem contextQ_exact (C:Code)(m:Nat):contextQ C (U m)=U (Q C (U m)):=by
  have hU:unaryOf id (U m)=U m:=by simp [unaryOf,U]
  have hsum:plus (unaryOf id) (num 2) (U m)=U (m+2):=
    plus_U _ _ _ _ _ hU rfl
  rw [contextQ,times_U,hsum,num]
  simp [U,Q,FixedInput.W]


def cap (C:Code):WF:=dec (times (contextQ C) (num 972))
theorem cap_rep (C:Code):WRep (cap C):=dec_rep _ (times_rep _ _ (contextQ_rep C) (num_rep _))
theorem cap_exact (C:Code)(hc:Legal .decision C)(m:Nat):
    (cap C (U m)).length+1=Q C (U m)*972:=by
  rw [cap,dec,times_U,contextQ_exact]
  simp only [num,U,predWord_unary,List.length_replicate]
  have hq:0<Q C (List.replicate m true):=Nat.mul_pos hc.1 (FixedInput.W_pos _)
  omega

/-- Uniform actual WRep word producer of the entire native seed-prefix
specialized code, not just polynomial output length. Its finite source
decision code C is fixed and no source computation is evaluated. -/
theorem seedCode_WRep (C:Code)(hc:Legal .decision C):
    ∃ f:Word→Word,WRep f ∧∀ m,f (U m)=markedCode .decision (code C (U m)):=by
  obtain ⟨rowF,hrow,exactRow⟩:=w_row C hc
  let body:Word→Word:=fun w=>PCMFlattenFull.flatten (tableOf rowF (cap C) id w)
  have hbody:WRep body:=wordComp PCMFlattenFull.flatten (tableOf rowF (cap C) id)
    PCMFlattenFull.flatten_rep (tableOf_rep PCMPermitTableFull.table _ _ _ hrow (cap_rep C) PCMIdentity.identity_rep)
  let header:Word→Word:=plus (contextQ C) (fun _=>[false])
  have hh:WRep header:=plus_rep _ _ (contextQ_rep C) (ProducerBasic.const_rep _)
  refine ⟨fun w=>mark (header w++body w),?_ ,?_⟩
  · exact wordComp mark (plus header body) PCMMarker.marker_rep (plus_rep _ _ hh hbody)
  intro m
  have hb:body (U m)=bodyBits .decision (Q C (U m)) (code C (U m)).rows:=by
    rw [show body (U m)=PCMFlattenFull.flatten (tableOf rowF (cap C) id (U m)) by rfl,
      tableOf_exact,cap_exact _ hc,PCMFlattenFull.flatten_encoded]
    unfold bodyBits blocks code
    simp only [List.map_map,id_eq]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    have hv:live C (m,i):=List.mem_range.mp hi
    exact exactRow (m,i) hv
  change mark (header (U m)++body (U m))=markedCode .decision (code C (U m))
  unfold markedCode
  rw [hb]
  change mark (contextQ C (U m)++[false]++_)=_
  rw [contextQ_exact]
  simp [U,code,List.append_assoc]

#print axioms w_action
#print axioms w_row
#print axioms seedCode_WRep
#print axioms n_vsym
#print axioms n_addr
#print axioms n_sourceDest
#print axioms n_sourceAct
#print axioms n_nextMode
#print axioms n_nextMove
#print axioms n_dest
end
end ATG.PaperII.BatchPrefixRuntime
