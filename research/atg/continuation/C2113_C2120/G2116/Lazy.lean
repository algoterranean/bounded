import Memo
namespace ATG.G2116
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.G2084 ATG.G2092 ATG.G2100 ATG.G2108 ATG.PaperII
noncomputable section
set_option maxHeartbeats 8000000

structure Trace where
 memo : MemoResult
 expanded : List Nat
 calls : Nat

def hitTrace (rs:List Row) (i:Nat) : Trace := ⟨⟨[],rs,i⟩,[],1⟩
def leafTrace (rawJ:Nat) (rs:List Row) (m:Nat) (op:Instr) (r:Row) : Trace :=
 ⟨memoAdd rs m op r,[rawJ],1⟩
def joinTrace (a b:Trace) : Trace :=
 ⟨joinMemo a.memo b.memo,a.expanded++b.expanded,a.calls+b.calls⟩
def finishTrace (j:Nat) (a:Trace) (op:Instr) (r:Row) : Trace :=
 ⟨joinMemo a.memo (memoAdd a.memo.rows r.result op r),a.expanded++[j],a.calls+1⟩

-- Direct lazy original-DAG traversal: never constructs a proof tree.
-- Fuel pays only original DAG depth. Every index read is a real row
-- number; the invariant below proves earlier references of accepted DAG.
def visit (raw:List Row) : Nat→Nat→List Row→Option Trace
 | 0,_,_=>none
 | k+1,j,rs=>
   if j<raw.length then
     let r:=raw.getD j default
     match findRow r.result rs with
     | some i=>some (hitTrace rs i)
     | none=>
       if r.tag=0 then
         some (leafTrace j rs r.result (.premise r.x) ⟨r.result,0,r.x,0,0⟩)
       else if r.tag=1 then
         match visit raw k r.x rs with
         | none=>none
         | some a=>
           match visit raw k r.y a.memo.rows with
           | none=>none
           | some b=>some (finishTrace j (joinTrace a b)
              (.resolution a.memo.ref b.memo.ref r.pivot) ⟨r.result,1,a.memo.ref,b.memo.ref,r.pivot⟩)
       else if r.tag=2 then
         match visit raw k r.x rs with
         | none=>none
         | some a=>some (finishTrace j a (.weaken a.memo.ref r.result) ⟨r.result,2,a.memo.ref,0,0⟩)
       else none
   else none

def ExpOK (raw start stop:List Row) (bound:Nat) (es:List Nat) : Prop :=
 es.Nodup ∧ ∀ i∈es,i<raw.length ∧ i≤bound ∧
 Row.resultAt raw i∉start.map Row.result ∧ Row.resultAt raw i∈stop.map Row.result

def VisitOK (bs:List Nat) (cap:Nat) (raw start:List Row) (j:Nat) (t:Trace) : Prop :=
 MemoOK bs cap start (Row.resultAt raw j) t.memo ∧
 ExpOK raw start t.memo.rows j t.expanded ∧
 t.calls≤2*t.expanded.length+1 ∧ t.memo.ops.length≤t.expanded.length

theorem rows_mono {bs cap rs out ops} (h:compileOps bs cap rs ops=some out) (x:Nat)
 (hx:x∈rs.map Row.result) : x∈out.map Row.result := by
 obtain ⟨tail,rfl,_⟩:=compileOps_shape bs cap rs out ops h
 simp[hx,List.map_append]

theorem resultAt_mem (rs:List Row) (j:Nat) (hi:j<rs.length) :
 Row.resultAt rs j∈rs.map Row.result := by
 exact List.mem_map.mpr ⟨rs[j],List.getElem_mem hi,by simp[Row.resultAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]⟩

theorem exp_join (bs:List Nat) (cap:Nat) (raw start mid stop:List Row) (a b:List Nat)
 (x y:Nat) (op1 op2:List Instr)
 (h1:compileOps bs cap start op1=some mid) (h2:compileOps bs cap mid op2=some stop)
 (ha:ExpOK raw start mid x a) (hb:ExpOK raw mid stop y b) :
 ExpOK raw start stop (max x y) (a++b) := by
 refine ⟨?_,?_⟩
 · apply List.pairwise_append.mpr
   refine ⟨ha.1,hb.1,?_⟩
   intro i hi j hj he
   subst j
   exact (hb.2 i hj).2.2.1 ((ha.2 i hi).2.2.2)
 · intro i hi
   rcases List.mem_append.mp hi with hi|hi
   · obtain ⟨hraw,hbound,hn,hp⟩:=ha.2 i hi
     exact ⟨hraw,Nat.le_trans hbound (Nat.le_max_left ..),hn,rows_mono h2 _ hp⟩
   · obtain ⟨hraw,hbound,hn,hp⟩:=hb.2 i hi
     exact ⟨hraw,Nat.le_trans hbound (Nat.le_max_right ..),fun hm=>hn (rows_mono h1 _ hm),hp⟩

theorem exp_finish (bs:List Nat) (cap:Nat) (raw start mid stop:List Row)
 (es:List Nat) (b j:Nat) (ops:List Instr)
 (he:ExpOK raw start mid b es) (hb:b<j) (hj:j<raw.length)
 (hmiss:Row.resultAt raw j∉start.map Row.result)
 (hfound:Row.resultAt raw j∈stop.map Row.result)
 (h:compileOps bs cap mid ops=some stop) :
 ExpOK raw start stop j (es++[j]) := by
 refine ⟨?_,?_⟩
 · apply List.pairwise_append.mpr
   refine ⟨he.1,by simp,?_⟩
   intro a ha z hz
   simp at hz
   subst z
   have hbound:=(he.2 a ha).2.1
   omega
 · intro i hi
   rcases List.mem_append.mp hi with hi|hi
   · obtain ⟨hr,hbound,hn,hp⟩:=he.2 i hi
     exact ⟨hr,by omega,hn,rows_mono h _ hp⟩
   · simp at hi
     subst i
     exact ⟨hj,Nat.le_refl _,hmiss,hfound⟩

theorem memoAdd_ops_le (rs:List Row) (m:Nat) (op:Instr) (r:Row) :
 (memoAdd rs m op r).ops.length≤1 := by unfold memoAdd;split<;>simp

theorem hit_ok (bs:List Nat) (cap:Nat) (raw rs:List Row) (j i:Nat)
 (he:findRow (Row.resultAt raw j) rs=some i) :
 VisitOK bs cap raw rs j (hitTrace rs i) := by
 obtain ⟨hi,hv⟩:=findRow_some _ _ _ he
 exact ⟨⟨rfl,hi,hv,fun h=>h⟩,⟨by simp[hitTrace],by simp[hitTrace]⟩,by simp[hitTrace],by simp[hitTrace]⟩

theorem leaf_ok (bs:List Nat) (cap:Nat) (raw rs:List Row) (j:Nat) (op:Instr) (r:Row)
 (hj:j<raw.length) (hm:r.result=Row.resultAt raw j)
 (hmiss:findRow (Row.resultAt raw j) rs=none)
 (hc:compileOps bs cap rs [op]=some (rs++[r])) :
 VisitOK bs cap raw rs j (leafTrace j rs r.result op r) := by
 let out:=memoAdd rs r.result op r
 have hOK:=memoAdd_ok bs cap rs r.result op r rfl hc
 have hOK':MemoOK bs cap rs (Row.resultAt raw j) out:=hm ▸ hOK
 have hfound:Row.resultAt raw j∈out.rows.map Row.result:=by
   rw[←hOK'.2.2.1];exact resultAt_mem out.rows out.ref hOK'.2.1
 refine ⟨hOK',?_,by simp[leafTrace],memoAdd_ops_le ..⟩
 constructor
 · simp[leafTrace]
 · intro i hi
   simp[leafTrace] at hi
   subst i
   exact ⟨hj,Nat.le_refl _,(findRow_none _ _).mp hmiss,hfound⟩

theorem finish_one_ok (bs:List Nat) (cap:Nat) (raw rs:List Row) (j x:Nat)
 (a:Trace) (r:Row) (op:Instr)
 (hj:j<raw.length) (hx:x<j)
 (ha:VisitOK bs cap raw rs x a)
 (hm:r.result=Row.resultAt raw j)
 (hmiss:findRow (Row.resultAt raw j) rs=none)
 (hc:compileOps bs cap a.memo.rows [op]=some (a.memo.rows++[r])) :
 VisitOK bs cap raw rs j (finishTrace j a op r) := by
 let e:=memoAdd a.memo.rows r.result op r
 have hOK:=memoAdd_ok bs cap a.memo.rows r.result op r rfl hc
 have hOK':MemoOK bs cap a.memo.rows (Row.resultAt raw j) e:=hm ▸ hOK
 have hfound:Row.resultAt raw j∈e.rows.map Row.result:=by
   rw[←hOK'.2.2.1];exact resultAt_mem e.rows e.ref hOK'.2.1
 refine ⟨joinMemo_ok bs cap rs a.memo e _ _ ha.1 hOK',?_,?_,?_⟩
 · exact exp_finish bs cap raw rs a.memo.rows e.rows a.expanded x j e.ops ha.2.1 hx hj
      ((findRow_none _ _).mp hmiss) hfound hOK'.1
 · have hb:=ha.2.2.1
   simp[finishTrace];omega
 · have hb:=ha.2.2.2
   have he:=memoAdd_ops_le a.memo.rows r.result op r
   simp[finishTrace,joinMemo]
   omega

theorem finish_two_ok (bs:List Nat) (cap:Nat) (raw rs:List Row) (j x y:Nat)
 (a b:Trace) (r:Row) (op:Instr)
 (hj:j<raw.length) (hx:x<j) (hy:y<j)
 (ha:VisitOK bs cap raw rs x a) (hb:VisitOK bs cap raw a.memo.rows y b)
 (hm:r.result=Row.resultAt raw j)
 (hmiss:findRow (Row.resultAt raw j) rs=none)
 (hc:compileOps bs cap b.memo.rows [op]=some (b.memo.rows++[r])) :
 VisitOK bs cap raw rs j (finishTrace j (joinTrace a b) op r) := by
 let e:=memoAdd b.memo.rows r.result op r
 have hOK:=memoAdd_ok bs cap b.memo.rows r.result op r rfl hc
 have hOK':MemoOK bs cap b.memo.rows (Row.resultAt raw j) e:=hm ▸ hOK
 have hfound:Row.resultAt raw j∈e.rows.map Row.result:=by
   rw[←hOK'.2.2.1];exact resultAt_mem e.rows e.ref hOK'.2.1
 refine ⟨joinMemo_ok bs cap rs (joinMemo a.memo b.memo) e _ _ (joinMemo_ok bs cap rs a.memo b.memo _ _ ha.1 hb.1) hOK',?_,?_,?_⟩
 · have hex:=exp_join bs cap raw rs a.memo.rows b.memo.rows a.expanded b.expanded x y
     a.memo.ops b.memo.ops ha.1.1 hb.1.1 ha.2.1 hb.2.1
   exact exp_finish bs cap raw rs b.memo.rows e.rows _ (max x y) j _ hex (by omega) hj
     ((findRow_none _ _).mp hmiss) hfound hOK'.1
 · have h1:=ha.2.2.1
   have h2:=hb.2.2.1
   simp[finishTrace,joinTrace];omega
 · have h1:=ha.2.2.2
   have h2:=hb.2.2.2
   have he:=memoAdd_ops_le b.memo.rows r.result op r
   simp[finishTrace,joinTrace,joinMemo];omega


theorem visit_ok (L:NumLaws) (bs:List Nat) (cap:Nat) (raw:List Row)
 (hv:validRows bs raw cap) (fuel j:Nat) (rs:List Row)
 (hj:j<raw.length) (hf:j<fuel) :
 ∃ t,visit raw fuel j rs=some t ∧ VisitOK bs cap raw rs j t := by
 induction fuel generalizing j rs with
 | zero=>omega
 | succ k ih=>
   let r:=raw.getD j default
   have hrow:rowValid bs raw cap j:=hv j hj
   obtain ⟨hcap,hkind⟩:=hrow
   simp only [visit,if_pos hj]
   change ∃ t,(match findRow r.result rs with
     | some i=>some (hitTrace rs i)
     | none=>_) =some t∧VisitOK bs cap raw rs j t
   cases hm:findRow r.result rs with
   | some i=>
     exact ⟨hitTrace rs i,rfl,hit_ok bs cap raw rs j i hm⟩
   | none=>
     rcases hkind with hbase|hres|hweak
     · let row:Row:=⟨r.result,0,r.x,0,0⟩
       have hc':bs.getD r.x 0<2^cap:=by rw[←hbase.2.2];exact hcap
       have hc:=compile_premise_exact bs cap rs r.x hbase.2.1 hc'
       rw[←hbase.2.2] at hc
       refine ⟨leafTrace j rs r.result (.premise r.x) row,?_,leaf_ok bs cap raw rs j _ row hj rfl hm hc⟩
       rw [if_pos hbase.1]
     · have hx:r.x<j:=hres.2.1
       have hy:r.y<j:=hres.2.2.1
       obtain ⟨a,hea,ha⟩:=ih r.x rs (by omega) (by omega)
       obtain ⟨b,heb,hb⟩:=ih r.y a.memo.rows (by omega) (by omega)
       have hax: a.memo.ref<b.memo.rows.length:=
         Nat.lt_of_lt_of_le ha.1.2.1 hb.1.length_mono
       have hay: b.memo.ref<b.memo.rows.length:=hb.1.2.1
       have hma:Row.resultAt b.memo.rows a.memo.ref=Row.resultAt raw r.x :=
         (hb.1.preserve a.memo.ref ha.1.2.1).trans ha.1.2.2.1
       have hmb:Row.resultAt b.memo.rows b.memo.ref=Row.resultAt raw r.y:=hb.1.2.2.1
       have hp:= (res_code_iff L ..).mp hres.2.2.2
       have he:=resolution_functional L _ _ _ _ hres.2.2.2
       have hfit:resolveMask (Row.resultAt b.memo.rows a.memo.ref) (Row.resultAt b.memo.rows b.memo.ref) r.pivot<2^cap:=by
         rw[hma,hmb,←he]
         exact hcap
       have hc:=compile_res_exact bs cap b.memo.rows a.memo.ref b.memo.ref r.pivot hax hay
          (by rw[hma];exact hp.1) (by rw[hmb];exact hp.2.1) hfit
       rw[hma,hmb,←he] at hc
       let row:Row:=⟨r.result,1,a.memo.ref,b.memo.ref,r.pivot⟩
       refine ⟨finishTrace j (joinTrace a b) (.resolution a.memo.ref b.memo.ref r.pivot) row,?_,
         finish_two_ok bs cap raw rs j r.x r.y a b row _ hj hx hy ha hb rfl hm hc⟩
       rw [if_neg (by have h:=hres.1;omega),if_pos hres.1]
       simp only [r] at hea heb
       rw[hea]
       dsimp only
       rw[heb]
     · have hx:r.x<j:=hweak.2.1
       obtain ⟨a,hea,ha⟩:=ih r.x rs (by omega) (by omega)
       have hc:=compile_weak_exact bs cap a.memo.rows a.memo.ref r.result ha.1.2.1 hcap
         (by rw[ha.1.2.2.1];exact hweak.2.2)
       let row:Row:=⟨r.result,2,a.memo.ref,0,0⟩
       refine ⟨finishTrace j a (.weaken a.memo.ref r.result) row,?_,
         finish_one_ok bs cap raw rs j r.x a row _ hj hx ha rfl hm hc⟩
       rw [if_neg (by have h:=hweak.1;omega),if_neg (by have h:=hweak.1;omega),if_pos hweak.1]
       simp only [r] at hea
       rw[hea]

theorem visit_call_bound (L:NumLaws) (bs:List Nat) (cap:Nat) (raw:List Row) (j:Nat)
 (hv:validRows bs raw cap) (hj:j<raw.length) (rs:List Row) :
 ∃ t,visit raw raw.length j rs=some t ∧ VisitOK bs cap raw rs j t ∧
 t.calls≤2*raw.length+1 ∧ t.memo.ops.length≤raw.length := by
 obtain ⟨t,ht,h⟩:=visit_ok L bs cap raw hv raw.length j rs hj hj
 have hlen:=nodup_subset_length t.expanded (List.range raw.length) h.2.1.1
     (fun i hi=>List.mem_range.mpr (h.2.1.2 i hi).1)
 rw[List.length_range] at hlen
 exact ⟨t,ht,h,by have hh:=h.2.2.1;omega,Nat.le_trans h.2.2.2 hlen⟩


structure GoalTrace where
 ops : List Instr
 rows : List Row
 refs : List Nat
 expanded : List Nat
 calls : Nat

def visitGoals (raw:List Row) (rs:List Row) : List Nat→Option GoalTrace
 | []=>some ⟨[],rs,[],[],0⟩
 | j::js=>
   match visit raw raw.length j rs with
   | none=>none
   | some a=>
     match visitGoals raw a.memo.rows js with
     | none=>none
     | some rest=>some ⟨a.memo.ops++rest.ops,rest.rows,a.memo.ref::rest.refs,a.expanded++rest.expanded,a.calls+rest.calls⟩

def GoalsOK (bs:List Nat) (cap:Nat) (raw start:List Row) (js:List Nat) (t:GoalTrace) : Prop :=
 compileOps bs cap start t.ops=some t.rows ∧
 ((start.map Row.result).Nodup→(t.rows.map Row.result).Nodup) ∧
 t.refs.length=js.length ∧
 (∀ i (hi:i<js.length),t.refs.getD i 0<t.rows.length ∧ Row.resultAt t.rows (t.refs.getD i 0)=Row.resultAt raw js[i]) ∧
 ExpOK raw start t.rows raw.length t.expanded ∧
 t.calls≤2*t.expanded.length+js.length ∧ t.ops.length≤t.expanded.length

theorem exp_weaken {raw start stop b b' es} (h:ExpOK raw start stop b es) (hb:b≤b') :
 ExpOK raw start stop b' es := by
 refine ⟨h.1,?_⟩
 intro i hi
 obtain ⟨hr,hbound,hn,hp⟩:=h.2 i hi
 exact ⟨hr,Nat.le_trans hbound hb,hn,hp⟩

theorem visitGoals_ok (L:NumLaws) (bs:List Nat) (cap:Nat) (raw:List Row)
 (hv:validRows bs raw cap) (rs:List Row) (js:List Nat)
 (hj:∀ i∈js,i<raw.length) :
 ∃ t,visitGoals raw rs js=some t ∧ GoalsOK bs cap raw rs js t := by
 induction js generalizing rs with
 | nil=>
   refine ⟨⟨[],rs,[],[],0⟩,rfl,?_⟩
   exact ⟨rfl,fun h=>h,rfl,by simp,⟨by simp,by simp⟩,by simp,by simp⟩
 | cons j js ih=>
   have hj':j<raw.length:=hj j (by simp)
   obtain ⟨a,hea,ha⟩:=visit_ok L bs cap raw hv raw.length j rs hj' hj'
   obtain ⟨rest,her,hr⟩:=ih a.memo.rows (fun i hi=>hj i (by simp[hi]))
   refine ⟨⟨a.memo.ops++rest.ops,rest.rows,a.memo.ref::rest.refs,a.expanded++rest.expanded,a.calls+rest.calls⟩,?_,?_⟩
   · simp[visitGoals,hea,her]
   · refine ⟨?_,fun h=>hr.2.1 (ha.1.2.2.2 h),?_,?_,?_,?_,?_⟩
     · rw[compileOps_append,ha.1.1]
       exact hr.1
     · simp[hr.2.2.1]
     · intro i hi
       cases i with
       | zero=>
         simp only [List.getD_cons_zero,List.getElem_cons_zero]
         have hlen:=compileOps_length bs cap a.memo.rows rest.rows rest.ops hr.1
         exact ⟨by have hh:=ha.1.2.1;omega,
           (compileOps_preserve bs cap a.memo.rows rest.rows rest.ops hr.1 a.memo.ref ha.1.2.1).trans ha.1.2.2.1⟩
       | succ i=>
         simp only [List.getD_cons_succ,List.getElem_cons_succ]
         exact hr.2.2.2.1 i (by simpa using hi)
     · have h:=exp_join bs cap raw rs a.memo.rows rest.rows a.expanded rest.expanded j raw.length
           a.memo.ops rest.ops ha.1.1 hr.1 ha.2.1 hr.2.2.2.2.1
       exact exp_weaken h (by omega)
     · have h1:=ha.2.2.1
       have h2:=hr.2.2.2.2.2.1
       simp;omega
     · have h1:=ha.2.2.2
       have h2:=hr.2.2.2.2.2.2
       simp;omega

theorem goal_call_bound {bs cap raw rs js t} (h:GoalsOK bs cap raw rs js t) :
 t.expanded.length≤raw.length ∧ t.calls≤2*raw.length+js.length ∧ t.ops.length≤raw.length := by
 have hlen:=nodup_subset_length t.expanded (List.range raw.length) h.2.2.2.2.1.1
    (fun i hi=>List.mem_range.mpr (h.2.2.2.2.1.2 i hi).1)
 rw[List.length_range] at hlen
 exact ⟨hlen,by have h':=h.2.2.2.2.2.1;omega,Nat.le_trans h.2.2.2.2.2.2 hlen⟩

theorem lazy_actual_packets (L:NumLaws) (bs:List Nat) (cap:Nat) (raw:List Row)
 (hv:validRows bs raw cap) (ks:CNF) (js:List Nat) (hj:js.length=ks.length)
 (hgoal:∀ i (hi:i<ks.length),js.getD i 0<raw.length ∧ Row.resultAt raw (js.getD i 0)=clauseMask ks[i])
 (hcap:∀ x∈bs,x<2^cap) :
 ∃ out:GoalTrace,
 let w:=tapeWidth bs out.rows out.refs ks
 visitGoals raw [] js=some out ∧
 (out.rows.map Row.result).Nodup ∧ out.rows.length≤raw.length ∧
 out.calls≤2*raw.length+ks.length ∧
 evalCode proofCode (a6 (carrier out.rows.length) w (packFields w.size bs)
   (carrier bs.length) (packFields w.size (rowFields out.rows)) cap)=1 ∧
 evalCode goalCode (a5 (carrier ks.length) w (packFields w.size (rowFields out.rows))
   (carrier out.rows.length) (packFields w.size (goalFields out.refs ks)))=1 := by
 have hm:∀ j∈js,j<raw.length:=by
   intro j h
   obtain ⟨i,hi,he⟩:=List.getElem_of_mem h
   have hi':i<ks.length:=by omega
   have hh:=(hgoal i hi').1
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,he] at hh
   exact hh
 obtain ⟨out,he,ho⟩:=visitGoals_ok L bs cap raw hv [] js hm
 have hb:=goal_call_bound ho
 have hlen:=compileOps_length bs cap [] out.rows out.ops ho.1
 have href:out.refs.length=ks.length:=ho.2.2.1.trans hj
 have htarget:∀ i (hi:i<ks.length),out.refs.getD i 0<out.rows.length ∧
     Row.resultAt out.rows (out.refs.getD i 0)=clauseMask ks[i]:=by
   intro i hi
   have hi':i<js.length:=by omega
   obtain ⟨ha,hb⟩:=ho.2.2.2.1 i hi'
   have hh:=(hgoal i hi).2
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi'] at hh
   exact ⟨ha,hb.trans hh⟩
 refine ⟨out,he,ho.2.1 (by simp),?_,by rw[←hj];exact hb.2.1,generated_script_accepts L bs cap out.ops out.rows out.refs ks ho.1 hcap href htarget⟩
 simp at hlen
 omega

-- Physical accepted source proof/goal arrays -> direct lazy actual row
-- generator. No conversion of old DAG to an explicit proof tree.
theorem direct_compact_accepted (L:NumLaws) (w bc lc gc cap:Nat)
 (bs:List Nat) (raw:List Row) (js:List Nat) (ks:CNF)
 (hbc:bc.size=bs.length) (hlc:lc.size=raw.length) (hgc:gc.size=ks.length) (hj:js.length=ks.length)
 (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields raw,x<2^w.size) (hg:∀ x∈goalFields js ks,x<2^w.size)
 (hcap:∀ x∈bs,x<2^cap)
 (hp:evalCode proofCode (a6 lc w (packFields w.size bs) bc (packFields w.size (rowFields raw)) cap)=1)
 (hq:evalCode goalCode (a5 gc w (packFields w.size (rowFields raw)) lc (packFields w.size (goalFields js ks)))=1) :
 ∃ out:GoalTrace,
 let w':=tapeWidth bs out.rows out.refs ks
 visitGoals raw [] js=some out ∧
 (out.rows.map Row.result).Nodup ∧ out.rows.length≤raw.length ∧ out.calls≤2*raw.length+ks.length ∧
 evalCode proofCode (a6 (carrier out.rows.length) w' (packFields w'.size bs)
    (carrier bs.length) (packFields w'.size (rowFields out.rows)) cap)=1 ∧
 evalCode goalCode (a5 (carrier ks.length) w' (packFields w'.size (rowFields out.rows))
    (carrier out.rows.length) (packFields w'.size (goalFields out.refs ks)))=1 :=
 lazy_actual_packets L bs cap raw (packed_proof_reflect L w bc lc cap bs raw hbc hlc hb hr hp)
 ks js hj (accepted_goal_reflect L w lc gc raw js ks hlc hgc hj hr hg hq) hcap


-- Exact number of equality comparisons in the actual findRow lookup.
def findRowCharged (m:Nat) : List Row→Option Nat×Nat
 | []=>(none,0)
 | r::rs=>
   if r.result=m then (some 0,1)
   else let q:=findRowCharged m rs; (q.1.map (·+1),q.2+1)

theorem findRowCharged_exact (m:Nat) (rs:List Row) :
 (findRowCharged m rs).1=findRow m rs ∧ (findRowCharged m rs).2≤rs.length := by
 induction rs with
 | nil=>exact ⟨rfl,by simp[findRowCharged]⟩
 | cons r rs ih=>
   by_cases h:r.result=m
   · simp[findRowCharged,findRow,h]
   · simp only [findRowCharged,findRow,if_neg h,ih.1,List.length_cons]
     exact ⟨True.intro,by have h:=ih.2;omega⟩

-- Uniform arithmetic comparison budget for the lookup sites:
-- at most one entrance lookup per demand and one memoAdd lookup
-- per expansion. Each has at most N actual stored masks when beginning
-- from empty; actual compare-bit runtime is separate.
theorem lazy_lookup_budget {bs cap raw js t} (h:GoalsOK bs cap raw [] js t) :
 (t.calls+t.expanded.length)*t.rows.length≤(3*raw.length+js.length)*raw.length := by
 have hb:=goal_call_bound h
 have hlen:=compileOps_length bs cap [] t.rows t.ops h.1
 simp at hlen
 apply Nat.mul_le_mul
 · omega
 · omega

#print axioms rows_mono
#print axioms resultAt_mem
#print axioms exp_join
#print axioms exp_finish
#print axioms memoAdd_ops_le
#print axioms hit_ok
#print axioms leaf_ok
#print axioms finish_one_ok
#print axioms finish_two_ok
#print axioms visit_ok
#print axioms visit_call_bound
#print axioms exp_weaken
#print axioms visitGoals_ok
#print axioms goal_call_bound
#print axioms lazy_actual_packets
#print axioms direct_compact_accepted
#print axioms findRowCharged_exact
#print axioms lazy_lookup_budget
end
end ATG.G2116
