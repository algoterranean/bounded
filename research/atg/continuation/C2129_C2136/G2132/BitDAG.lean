import G2132base
namespace ATG.G2132
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.G2084 ATG.G2092 ATG.G2100 ATG.G2108 ATG.G2116 ATG.G2124 ATG.PaperII
noncomputable section
set_option maxHeartbeats 8000000

-- Explicit finite mask words, ordinary bounded indices. Raw source has
-- already been physically accepted; no numeric cap enters this traversal.
structure BitRow where
 mask:Word
 tag:Nat
 x:Nat
 y:Nat
 pivot:Nat
 deriving Inhabited

def enc (w:Nat) (r:Row):BitRow:=⟨maskWord w r.result,r.tag,r.x,r.y,r.pivot⟩
def encRows (w:Nat) (rs:List Row):List BitRow:=rs.map (enc w)
def resultFit (w:Nat) (rs:List Row):Prop:=∀ r∈rs,r.result<2^w

-- Actual full Boolean comparison, count every pair of bits even on
-- a mismatch (strict pair construction computes both recursive fields).
def eqScan : Word→Word→Bool×Nat
 | [],[]=>(true,0)
 | a::as,b::bs=>let r:=eqScan as bs;((a==b)&&r.1,r.2+1)
 | _,_=>(false,0)

theorem eqScan_exact (a b:Word) (h:a.length=b.length):
 ((eqScan a b).1=true ↔ a=b) ∧ (eqScan a b).2=a.length := by
 induction a generalizing b with
 | nil=>cases b <;> simp_all[eqScan]
 | cons a as ih=>
   cases b with
   | nil=>simp at h
   | cons b bs=>
     have h':as.length=bs.length:=by simpa using h
     obtain ⟨he,hc⟩:=ih bs h'
     simp[eqScan,he,hc]

-- Explicit bit-word lookup, one equality scan per inspected stored row.
-- Charge actual paired-bit comparisons plus a row probe (even zero-width).
def findBits (m:Word) : List BitRow→Option Nat×Nat
 | []=>(none,0)
 | r::rs=>
   let c:=eqScan r.mask m
   if c.1 then (some 0,c.2+1)
   else let t:=findBits m rs;(t.1.map (·+1),c.2+1+t.2)

theorem findBits_exact (w m:Nat) (rs:List Row) (hm:m<2^w) (hf:resultFit w rs):
 (findBits (maskWord w m) (encRows w rs)).1=findRow m rs ∧
 (findBits (maskWord w m) (encRows w rs)).2≤(w+1)*rs.length := by
 induction rs with
 | nil=>simp[encRows,findBits,findRow]
 | cons r rs ih=>
   have hr:=hf r (by simp)
   obtain ⟨he,hc⟩:=eqScan_exact (maskWord w r.result) (maskWord w m)
     (by simp[maskWord,bitWord_length])
   rw[maskWord_exact _ _ _ hr hm] at he
   have hcw:(eqScan (maskWord w r.result) (maskWord w m)).2=w:=by
     rw[hc];exact bitWord_length _ _
   obtain ⟨hi,hb⟩:=ih (fun r hr=>hf r (by simp[hr]))
   by_cases h:r.result=m
   · have ht:=he.mpr h
     simp only [encRows,List.map_cons,findBits,enc,ht,if_true,hcw,findRow,if_pos h]
     simp[Nat.mul_succ]
   · have ht:(eqScan (maskWord w r.result) (maskWord w m)).1=false:=by
       cases hq:(eqScan (maskWord w r.result) (maskWord w m)).1
       · rfl
       · exact False.elim (h (he.mp hq))
     simp only [encRows,List.map_cons,findBits,enc,ht,Bool.false_eq_true,if_false,hcw,findRow,if_neg h]
     change (findBits (maskWord w m) (encRows w rs)).1.map (·+1)=(findRow m rs).map (·+1) ∧ _
     rw[hi]
     constructor
     · rfl
     · change w+1+(findBits (maskWord w m) (encRows w rs)).2≤(w+1)*(rs.length+1)
       rw[Nat.mul_succ]
       omega

theorem encRows_get (w:Nat) (rs:List Row) (j:Nat) (hj:j<rs.length):
 (encRows w rs).getD j default=enc w (rs.getD j default) := by
 have hm:j<(encRows w rs).length:=by simpa[encRows] using hj
 rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hm,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
 simp[encRows]

theorem resultFit_append {w:Nat} {a b:List Row} (ha:resultFit w a) (hb:resultFit w b):
 resultFit w (a++b) := by
 intro r h
 rcases List.mem_append.mp h with h|h
 · exact ha r h
 · exact hb r h

theorem fit_valid {bs:List Nat} {rs:List Row} {w:Nat} (hv:validRows bs rs w):
 resultFit w rs := by
 intro r hr
 obtain ⟨j,hj,he⟩:=List.getElem_of_mem hr
 have hh:=(hv j hj).1
 rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,he] at hh
 exact hh

-- Bit memo-add and trace. Only the mask list is searched. Row carries
-- literal source-result bits and actual remapped indices; no numerical
-- mask equality or cap power occurs.
structure BitMemo where
 rows:List BitRow
 ref:Nat
 charge:Nat

def bitAdd (rs:List BitRow) (r:BitRow):BitMemo :=
 let q:=findBits r.mask rs
 match q.1 with
 | some i=>⟨rs,i,q.2⟩
 | none=>⟨rs++[r],rs.length,q.2⟩

theorem bitAdd_exact (w:Nat) (rs:List Row) (r:Row) (op:Instr)
 (hf:resultFit w rs) (hr:r.result<2^w):
 let a:=bitAdd (encRows w rs) (enc w r)
 let b:=memoAdd rs r.result op r
 a.rows=encRows w b.rows ∧ a.ref=b.ref ∧ a.charge≤(w+1)*rs.length := by
 obtain ⟨he,hc⟩:=findBits_exact w r.result rs hr hf
 simp only [bitAdd,memoAdd,enc]
 change (let a:=match (findBits (maskWord w r.result) (encRows w rs)).1 with
   | some i=>({rows:=encRows w rs,ref:=i,charge:=(findBits (maskWord w r.result) (encRows w rs)).2}:BitMemo)
   | none=>⟨encRows w rs++[enc w r],(encRows w rs).length,(findBits (maskWord w r.result) (encRows w rs)).2⟩
  let b:=match findRow r.result rs with
   | some i=>({ops:=[],rows:=rs,ref:=i}:MemoResult)
   | none=>⟨[op],rs++[r],rs.length⟩
  a.rows=encRows w b.rows ∧ a.ref=b.ref ∧ a.charge≤(w+1)*rs.length)
 rw[he]
 cases h:findRow r.result rs <;> simp[encRows] <;> exact hc

structure BitTrace where
 rows:List BitRow
 ref:Nat
 calls:Nat
 expanded:Nat
 charge:Nat

def bitFinish (r:BitRow) (a:BitTrace) (extraCalls extraExp extraCharge:Nat):BitTrace :=
 let b:=bitAdd a.rows r
 ⟨b.rows,b.ref,a.calls+extraCalls+1,a.expanded+extraExp+1,a.charge+extraCharge+b.charge⟩

def visitBits (raw:List BitRow):Nat→Nat→List BitRow→Option BitTrace
 | 0,_,_=>none
 | k+1,j,rs=>
   if j<raw.length then
     let r:=raw.getD j default
     let q:=findBits r.mask rs
     match q.1 with
     | some i=>some ⟨rs,i,1,0,q.2⟩
     | none=>
       if r.tag=0 then
         let b:=bitAdd rs ⟨r.mask,0,r.x,0,0⟩
         some ⟨b.rows,b.ref,1,1,q.2+b.charge⟩
       else if r.tag=1 then
         match visitBits raw k r.x rs with
         | none=>none
         | some a=>
           match visitBits raw k r.y a.rows with
           | none=>none
           | some b=>some (bitFinish ⟨r.mask,1,a.ref,b.ref,r.pivot⟩ b a.calls a.expanded (a.charge+q.2))
       else if r.tag=2 then
         match visitBits raw k r.x rs with
         | none=>none
         | some a=>some (bitFinish ⟨r.mask,2,a.ref,0,0⟩ a 0 0 q.2)
       else none
   else none

-- Exact numeric-to-bit representation, with charged bit scans bounded
-- by all actual lookup sites and final physically stored rows.
def Rel (w:Nat) (a:BitTrace) (t:Trace):Prop :=
 a.rows=encRows w t.memo.rows ∧ a.ref=t.memo.ref ∧ a.calls=t.calls ∧
 a.expanded=t.expanded.length ∧
 a.charge≤(a.calls+a.expanded)*((w+1)*t.memo.rows.length)

theorem charge_mono (w n m c e q:Nat) (hn:n≤m)
 (h:q≤(c+e)*((w+1)*n)):q≤(c+e)*((w+1)*m):=
 Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn))

theorem one_charge (k c e x y z:Nat)
 (hx:x≤(c+e)*k) (hy:y≤k) (hz:z≤k):
 x+y+z≤(c+1+ (e+1))*k := by
 have h:=Nat.add_le_add (Nat.add_le_add hx hy) hz
 rw[show (c+1+(e+1))*k=(c+e)*k+k+k by rw[show c+1+(e+1)=c+e+1+1 by omega];simp[Nat.add_mul]]
 exact h

theorem two_charge (k c d e f x y z u:Nat)
 (hx:x≤(c+e)*k) (hy:y≤(d+f)*k) (hz:z≤k) (hu:u≤k):
 y+(x+z)+u≤(c+d+1+(e+f+1))*k := by
 have h:=Nat.add_le_add (Nat.add_le_add hy (Nat.add_le_add hx hz)) hu
 rw[show (c+d+1+(e+f+1))*k=(d+f)*k+((c+e)*k+k)+k by rw[show c+d+1+(e+f+1)=(d+f)+(c+e)+1+1 by omega];simp[Nat.add_mul,Nat.add_assoc,Nat.two_mul]]
 exact h

-- Strong actual universal simulation on accepted source and current
-- compiled prefix. The recursive machine reads only encoded mask words
-- and bounded reference/tag fields, not numeric masks.
theorem bitVisit_actual (L:NumLaws) (bs:List Nat) (w:Nat) (raw:List Row)
 (hv:validRows bs raw w) (fuel j:Nat) (rs:List Row)
 (hvs:validRows bs rs w) (hj:j<raw.length) (hf:j<fuel):
 ∃ t a,visit raw fuel j rs=some t ∧
 visitBits (encRows w raw) fuel j (encRows w rs)=some a ∧
 VisitOK bs w raw rs j t ∧ Rel w a t := by
 induction fuel generalizing j rs with
 | zero=>omega
 | succ k ih=>
   let r:=raw.getD j default
   have hrow:rowValid bs raw w j:=hv j hj
   change r.result<2^w ∧ ((r.tag=0 ∧ r.x<bs.length ∧ r.result=bs.getD r.x 0) ∨
     (r.tag=1 ∧ r.x<j ∧ r.y<j ∧ evalCode resCode (a4 (Row.resultAt raw r.x) (Row.resultAt raw r.y) r.result r.pivot)=1) ∨
     (r.tag=2 ∧ r.x<j ∧ evalCode weakCode (a2 (Row.resultAt raw r.x) r.result)=1)) at hrow
   obtain ⟨hr,hkind⟩:=hrow
   have hraw:j<(encRows w raw).length:=by simpa[encRows] using hj
   have hget:=encRows_get w raw j hj
   change (encRows w raw).getD j default=enc w r at hget
   have ⟨hq,hc⟩:=findBits_exact w r.result rs hr (fit_valid hvs)
   obtain ⟨t,ht,ho⟩:=visit_ok L bs w raw hv (k+1) j rs hj hf
   simp only [visit,if_pos hj] at ht
   change (match findRow r.result rs with
      | some i=>some (hitTrace rs i)
      | none=>_) =some t at ht
   by_cases hh: (findRow r.result rs).isSome
   · cases he:findRow r.result rs with
     | none=>simp[he] at hh
     | some i=>
       rw[he] at ht
       cases ht
       refine ⟨hitTrace rs i,⟨encRows w rs,i,1,0,(findBits (maskWord w r.result) (encRows w rs)).2⟩,?_,?_,ho,?_⟩
       · simp only[visit,if_pos hj]
         change (match findRow r.result rs with | some _=>some _ | none=>_) =some _
         rw[he]
       · simp only [visitBits,if_pos hraw,hget,enc]
         change (match (findBits (maskWord w r.result) (encRows w rs)).1 with | some a=>some _ | none=>_) =some _
         rw[hq,he]
       · exact ⟨rfl,rfl,rfl,rfl,by simpa[hitTrace] using hc⟩
   · have hm:findRow r.result rs=none:=by cases he:findRow r.result rs <;> simp_all
     rw[hm] at ht
     rcases hkind with hbase|hres|hweak
     · let row:Row:=⟨r.result,0,r.x,0,0⟩
       let a:=bitAdd (encRows w rs) (enc w row)
       rw[if_pos hbase.1] at ht
       cases ht
       obtain ⟨ha,hb,hd⟩:=bitAdd_exact w rs row (.premise r.x) (fit_valid hvs) hr
       have hlen:rs.length≤(leafTrace j rs r.result (.premise r.x) row).memo.rows.length:=ho.1.length_mono
       refine ⟨leafTrace j rs r.result (.premise r.x) row,⟨a.rows,a.ref,1,1,(findBits (maskWord w r.result) (encRows w rs)).2+a.charge⟩,?_,?_,ho,?_⟩
       · simp only[visit,if_pos hj]
         change (match findRow r.result rs with | some _=>some _ | none=>_) =some _
         rw[hm,if_pos hbase.1]
       · simp only [visitBits,if_pos hraw,hget,enc]
         change (match (findBits (maskWord w r.result) (encRows w rs)).1 with | some _=>some _ | none=>_) =some _
         rw[hq,hm,if_pos hbase.1]
         rfl
       · refine ⟨ha,hb,rfl,rfl,?_⟩
         have hc':=(Nat.le_trans hc (Nat.mul_le_mul_left (w+1) hlen))
         have hd':=(Nat.le_trans hd (Nat.mul_le_mul_left (w+1) hlen))
         have h:=Nat.add_le_add hc' hd'
         simpa[leafTrace,Nat.two_mul] using h
     · have htag:r.tag=1:=hres.1
       have hx:r.x<j:=hres.2.1
       have hy:r.y<j:=hres.2.2.1
       obtain ⟨a,aa,hea,heaa,ha,ra⟩:=ih r.x rs hvs (by omega) (by omega)
       have hva:=compileOps_valid L bs w rs a.memo.rows a.memo.ops hvs ha.1.1
       obtain ⟨b,bb,heb,hebb,hb,rb⟩:=ih r.y a.memo.rows hva (by omega) (by omega)
       have hvb:=compileOps_valid L bs w a.memo.rows b.memo.rows b.memo.ops hva hb.1.1
       let op:=Instr.resolution a.memo.ref b.memo.ref r.pivot
       let row:Row:=⟨r.result,1,a.memo.ref,b.memo.ref,r.pivot⟩
       have ht0:t=finishTrace j (joinTrace a b) op row:=by
         rw[if_neg (by omega : r.tag≠0),if_pos hres.1,hea] at ht
         dsimp only at ht
         rw[heb] at ht
         exact (Option.some.inj ht).symm
       subst t
       let ba:=bitAdd (encRows w b.memo.rows) (enc w row)
       obtain ⟨hba,hbr,hbd⟩:=bitAdd_exact w b.memo.rows row op (fit_valid hvb) hr
       let out:=bitFinish ⟨r.result |> maskWord w,1,aa.ref,bb.ref,r.pivot⟩ bb aa.calls aa.expanded (aa.charge+(findBits (maskWord w r.result) (encRows w rs)).2)
       -- Actual traversal follows original earlier references, and uses
       -- the same stored bit masks at each sequential child.
       refine ⟨_,out,?_,?_,ho,?_⟩
       · simp only[visit,if_pos hj]
         change (match findRow r.result rs with | some _=>some _ | none=>_) =some _
         rw[hm,if_neg (by omega:r.tag≠0),if_pos hres.1,hea]
         dsimp only
         rw[heb]
       · simp only [visitBits,if_pos hraw,hget,enc]
         change (match (findBits (maskWord w r.result) (encRows w rs)).1 with | some _=>some _ | none=>_) =some _
         rw[hq,hm,if_neg (by omega:r.tag≠0),if_pos hres.1,heaa]
         dsimp only
         rw[ra.1,hebb]
       · have hlast:b.memo.rows.length≤(finishTrace j (joinTrace a b) op row).memo.rows.length:=by
           unfold finishTrace joinTrace joinMemo
           unfold memoAdd
           split <;> simp
         have hma:a.memo.rows.length≤b.memo.rows.length:=hb.1.length_mono
         have hms:rs.length≤a.memo.rows.length:=ha.1.length_mono
         unfold out bitFinish
         rw[rb.1,ra.2.1,rb.2.1,ra.2.2.1,rb.2.2.1,ra.2.2.2.1,rb.2.2.2.1]
         change Rel w ⟨ba.rows,ba.ref,_,_,_⟩ _
         refine ⟨hba,hbr,?_,?_,?_⟩
         · simp[finishTrace,joinTrace,Nat.add_comm]
         · simp[finishTrace,joinTrace];omega
         · have hA:=charge_mono w _ _ _ _ _ (Nat.le_trans hma hlast) ra.2.2.2.2
           have hB:=charge_mono w _ _ _ _ _ hlast rb.2.2.2.2
           rw[ra.2.2.1,ra.2.2.2.1] at hA
           rw[rb.2.2.1,rb.2.2.2.1] at hB
           have hC:=Nat.le_trans hc (Nat.mul_le_mul_left (w+1) (Nat.le_trans hms (Nat.le_trans hma hlast)))
           have hD:=Nat.le_trans hbd (Nat.mul_le_mul_left (w+1) hlast)
           simpa[finishTrace,joinTrace,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using two_charge _ _ _ _ _ _ _ _ _ hA hB hC hD
     · have htag:r.tag=2:=hweak.1
       have hx:r.x<j:=hweak.2.1
       obtain ⟨a,aa,hea,heaa,ha,ra⟩:=ih r.x rs hvs (by omega) (by omega)
       have hva:=compileOps_valid L bs w rs a.memo.rows a.memo.ops hvs ha.1.1
       let op:=Instr.weaken a.memo.ref r.result
       let row:Row:=⟨r.result,2,a.memo.ref,0,0⟩
       have ht0:t=finishTrace j a op row:=by
         rw[if_neg (by omega:r.tag≠0),if_neg (by omega:r.tag≠1),if_pos hweak.1,hea] at ht
         exact (Option.some.inj ht).symm
       subst t
       let ba:=bitAdd (encRows w a.memo.rows) (enc w row)
       obtain ⟨hba,hbr,hbd⟩:=bitAdd_exact w a.memo.rows row op (fit_valid hva) hr
       let out:=bitFinish ⟨maskWord w r.result,2,aa.ref,0,0⟩ aa 0 0 (findBits (maskWord w r.result) (encRows w rs)).2
       refine ⟨_,out,?_,?_,ho,?_⟩
       · simp only[visit,if_pos hj]
         change (match findRow r.result rs with | some _=>some _ | none=>_) =some _
         rw[hm,if_neg (by omega:r.tag≠0),if_neg (by omega:r.tag≠1),if_pos hweak.1,hea]
       · simp only[visitBits,if_pos hraw,hget,enc]
         change (match (findBits (maskWord w r.result) (encRows w rs)).1 with | some _=>some _ | none=>_) =some _
         rw[hq,hm,if_neg (by omega:r.tag≠0),if_neg (by omega:r.tag≠1),if_pos hweak.1,heaa]
       · have hlast:a.memo.rows.length≤(finishTrace j a op row).memo.rows.length:=by
           unfold finishTrace joinMemo memoAdd
           split <;> simp
         have hms:rs.length≤a.memo.rows.length:=ha.1.length_mono
         unfold out bitFinish
         rw[ra.1,ra.2.1,ra.2.2.1,ra.2.2.2.1]
         change Rel w ⟨ba.rows,ba.ref,_,_,_⟩ _
         refine ⟨hba,hbr,?_,?_,?_⟩
         · simp[finishTrace]
         · simp[finishTrace]
         · have hA:=charge_mono w _ _ _ _ _ hlast ra.2.2.2.2
           rw[ra.2.2.1,ra.2.2.2.1] at hA
           have hC:=Nat.le_trans hc (Nat.mul_le_mul_left (w+1) (Nat.le_trans hms hlast))
           have hD:=Nat.le_trans hbd (Nat.mul_le_mul_left (w+1) hlast)
           simpa[finishTrace] using one_charge _ _ _ _ _ _ hA hC hD

structure BitGoals where
 rows:List BitRow
 refs:List Nat
 calls:Nat
 expanded:Nat
 charge:Nat

def bitsGoals (raw:List BitRow) (rs:List BitRow):List Nat→Option BitGoals
 | []=>some ⟨rs,[],0,0,0⟩
 | j::js=>
   match visitBits raw raw.length j rs with
   | none=>none
   | some a=>
     match bitsGoals raw a.rows js with
     | none=>none
     | some b=>some ⟨b.rows,a.ref::b.refs,a.calls+b.calls,a.expanded+b.expanded,a.charge+b.charge⟩

def GoalRel (w:Nat) (a:BitGoals) (t:GoalTrace):Prop :=
 a.rows=encRows w t.rows ∧ a.refs=t.refs ∧ a.calls=t.calls ∧
 a.expanded=t.expanded.length ∧
 a.charge≤(a.calls+a.expanded)*((w+1)*t.rows.length)

theorem bitsGoals_actual (L:NumLaws) (bs:List Nat) (w:Nat) (raw:List Row)
 (hv:validRows bs raw w) (rs:List Row) (hvs:validRows bs rs w) (js:List Nat)
 (hj:∀ j∈js,j<raw.length):
 ∃ t a,visitGoals raw rs js=some t ∧
 bitsGoals (encRows w raw) (encRows w rs) js=some a ∧
 GoalsOK bs w raw rs js t ∧ GoalRel w a t := by
 induction js generalizing rs with
 | nil=>
   obtain ⟨t,ht,ho⟩:=visitGoals_ok L bs w raw hv rs [] hj
   simp only[visitGoals] at ht
   cases ht
   exact ⟨_,⟨encRows w rs,[],0,0,0⟩,rfl,rfl,ho,⟨rfl,rfl,rfl,rfl,by simp⟩⟩
 | cons j js ih=>
   have hj':j<raw.length:=hj j (by simp)
   obtain ⟨a,aa,hea,heaa,ha,ra⟩:=bitVisit_actual L bs w raw hv raw.length j rs hvs hj' hj'
   have hva:=compileOps_valid L bs w rs a.memo.rows a.memo.ops hvs ha.1.1
   obtain ⟨b,bb,heb,hebb,hb,rb⟩:=ih a.memo.rows hva (fun j h=>hj j (by simp[h]))
   obtain ⟨t,ht,ho⟩:=visitGoals_ok L bs w raw hv rs (j::js) hj
   have he:t=⟨a.memo.ops++b.ops,b.rows,a.memo.ref::b.refs,a.expanded++b.expanded,a.calls+b.calls⟩:=by
     simp only[visitGoals,hea] at ht
     rw[heb] at ht
     exact (Option.some.inj ht).symm
   subst t
   refine ⟨_,⟨bb.rows,aa.ref::bb.refs,aa.calls+bb.calls,aa.expanded+bb.expanded,aa.charge+bb.charge⟩,?_,?_,ho,?_⟩
   · simp[visitGoals,hea,heb]
   · have hlen:(encRows w raw).length=raw.length:=by simp[encRows]
     simp only[bitsGoals,hlen]
     change (match visitBits (encRows w raw) raw.length j (encRows w rs) with | none=>none | some _=>_) =some _
     rw[heaa]
     dsimp only
     rw[ra.1,hebb]
   · refine ⟨rb.1,by simp[ra.2.1,rb.2.1],by simp[ra.2.2.1,rb.2.2.1],by simp[ra.2.2.2.1,rb.2.2.2.1],?_⟩
     have hl:=compileOps_length bs w a.memo.rows b.rows b.ops hb.1
     have hA:=charge_mono w _ _ _ _ _ (by omega : a.memo.rows.length≤b.rows.length) ra.2.2.2.2
     have hB:=rb.2.2.2.2
     have h:=Nat.add_le_add hA hB
     simp only [Nat.add_mul] at h ⊢
     rw[ra.2.2.1,rb.2.2.1,ra.2.2.2.1,rb.2.2.2.1] at h
     simp only [List.length_append] at *
     rw[ra.2.2.1,rb.2.2.1,ra.2.2.2.1,rb.2.2.2.1]
     omega

theorem bitsNat_mask_exact (s m:Nat) (hm:m<2^s):
 bitsNat (maskWord s m)=m := by
 apply Nat.eq_of_testBit_eq
 intro i
 rw[bitsNat_test]
 by_cases hi:i<s
 · unfold maskWord
   rw[bitWord_at _ _ _ hi,Nat.testBit_eq_decide_div_mod_eq]
   rfl
 · have hb:B m i=0:=by
     have h:=B_bit m i
     by_cases he:B m i=1
     · exact False.elim (hi (bounded_bit_index m i s hm he))
     · omega
   have hl:(maskWord s m).length≤i:=by
     unfold maskWord
     rw[bitWord_length]
     omega
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_none hl,Nat.testBit_eq_decide_div_mod_eq]
   unfold B at hb
   simp[hb]

def dec (r:BitRow):Row:=⟨bitsNat r.mask,r.tag,r.x,r.y,r.pivot⟩
theorem dec_enc (w:Nat) (r:Row) (h:r.result<2^w):dec (enc w r)=r := by
 cases r
 simp[dec,enc,bitsNat_mask_exact _ _ h]

theorem decode_rows (w:Nat) (rs:List Row) (h:resultFit w rs):
 (encRows w rs).map dec=rs := by
 induction rs with
 | nil=>rfl
 | cons r rs ih=>
   have hr:=h r (by simp)
   have hh:=ih (fun x hx=>h x (by simp[hx]))
   change dec (enc w r)::(encRows w rs).map dec=r::rs
   rw[dec_enc _ _ hr,hh]

-- Physically accepted original arrays yield actual encoded bit traversal
-- with mask comparison charge, then actual fixed-width regenerated
-- packets via decoding exact bit words. Cap is retained unchanged.
theorem actual_bit_compact (L:NumLaws) (w bc lc gc cap:Nat)
 (bs:List Nat) (raw:List Row) (js:List Nat) (ks:CNF)
 (hbc:bc.size=bs.length) (hlc:lc.size=raw.length) (hgc:gc.size=ks.length) (hj:js.length=ks.length)
 (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields raw,x<2^w.size) (hg:∀ x∈goalFields js ks,x<2^w.size)
 (hcap:∀ x∈bs,x<2^cap)
 (hp:evalCode proofCode (a6 lc w (packFields w.size bs) bc (packFields w.size (rowFields raw)) cap)=1)
 (hq:evalCode goalCode (a5 gc w (packFields w.size (rowFields raw)) lc (packFields w.size (goalFields js ks)))=1):
 ∃ a:BitGoals,
 let W:=budget w.size raw.length bs.length
 let nw:=carrier W
 let rs:=a.rows.map dec
 bitsGoals (encRows w.size raw) [] js=some a ∧
 rs.length≤raw.length ∧ a.calls≤2*raw.length+ks.length ∧ a.expanded≤raw.length ∧
 a.charge≤((3*raw.length+ks.length)*((w.size+1)*raw.length)) ∧
 evalCode proofCode (a6 (carrier rs.length) nw (packFields W bs)
    (carrier bs.length) (packFields W (rowFields rs)) cap)=1 ∧
 evalCode goalCode (a5 (carrier ks.length) nw (packFields W (rowFields rs))
    (carrier rs.length) (packFields W (goalFields a.refs ks)))=1 := by
 have hv0:=packed_proof_reflect L w bc lc cap bs raw hbc hlc hb hr hp
 have hv:=tighten_valid bs raw cap w.size hv0 hr
 have hgo:=accepted_goal_reflect L w lc gc raw js ks hlc hgc hj hr hg hq
 have hm:∀ j∈js,j<raw.length:=by
   intro j h
   obtain ⟨i,hi,he⟩:=List.getElem_of_mem h
   have hi':i<ks.length:=by omega
   have hh:=(hgo i hi').1
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,he] at hh
   exact hh
 obtain ⟨t,a,ht,ha,ho,rel⟩:=bitsGoals_actual L bs w.size raw hv [] (by simp[validRows]) js hm
 obtain ⟨u,hu,hlen,hcalls,hfit,hp',hq',_⟩:=fixed_width_compact L w bc lc gc cap bs raw js ks hbc hlc hgc hj hb hr hg hcap hp hq
 have eq:t=u:=Option.some.inj (ht.symm.trans hu)
 subst u
 have hvout:=compileOps_valid L bs w.size [] t.rows t.ops (by simp[validRows]) ho.1
 have hd:a.rows.map dec=t.rows:=by rw[rel.1,decode_rows _ _ (fit_valid hvout)]
 have hbound:=goal_call_bound ho
 refine ⟨a,ha,?_,?_,?_,?_,?_,?_⟩
 · rw[hd];exact hlen
 · rw[rel.2.2.1];exact hcalls
 · rw[rel.2.2.2.1];exact hbound.1
 · apply Nat.le_trans rel.2.2.2.2
   apply Nat.mul_le_mul
   · rw[rel.2.2.1,rel.2.2.2.1]
     omega
   · exact Nat.mul_le_mul_left _ hlen
 · rw[hd];exact hp'
 · rw[hd,rel.2.1];exact hq'

-- Exact historical little-endian packet serialization as concatenated
-- fixed-width fields, including leading zero padding in every field.
def serialFields (s:Nat) (xs:List Nat):Word := (xs.map (maskWord s)).flatten

theorem bitsNat_append (a b:Word):
 bitsNat (a++b)=bitsNat a+2^a.length*bitsNat b := by
 induction a with
 | nil=>simp[bitsNat]
 | cons x xs ih=>
   simp only[List.cons_append,bitsNat,List.length_cons,ih,Nat.pow_succ,Nat.mul_add]
   rw[show 2*(2^xs.length*bitsNat b)=2^xs.length*2*bitsNat b by ac_rfl]
   omega

theorem serialFields_length (s:Nat) (xs:List Nat):
 (serialFields s xs).length=s*xs.length := by
 induction xs with
 | nil=>simp[serialFields]
 | cons x xs ih=>
   simp only[serialFields,List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
   have h: (maskWord s x).length=s:=bitWord_length _ _
   rw[h]
   change s+(serialFields s xs).length=s*(xs.length+1)
   rw[ih,Nat.mul_succ]
   omega

theorem serialFields_numeric (s:Nat) (xs:List Nat) (h:∀ x∈xs,x<2^s):
 bitsNat (serialFields s xs)=packFields s xs := by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   have hx:=h x (by simp)
   have hh:=ih (fun x hx=>h x (by simp[hx]))
   change bitsNat (maskWord s x++serialFields s xs)=x+2^s*packFields s xs
   have hl:(maskWord s x).length=s:=bitWord_length _ _
   rw[bitsNat_append,bitsNat_mask_exact _ _ hx,hl,hh]

theorem equal_word_numeric (a b:Word) (hl:a.length=b.length) (he:bitsNat a=bitsNat b):a=b := by
 apply List.ext_getElem hl
 intro i hi hj
 have h:=congrArg (fun x:Nat=>x.testBit i) he
 dsimp only at h
 rw[bitsNat_test,bitsNat_test,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at h
 exact h

theorem serialFields_exact (s:Nat) (xs:List Nat) (h:∀ x∈xs,x<2^s):
 serialFields s xs=maskWord (s*xs.length) (packFields s xs) := by
 apply equal_word_numeric
 · rw[serialFields_length];exact (bitWord_length _ _).symm
 · rw[serialFields_numeric _ _ h,bitsNat_mask_exact _ _ (pack_lt _ _ h)]

-- Split the actual packet bit tape into paid field blocks, without
-- using the numeric packed integer or shifting by enormous cap.
def readFields (s:Nat):Nat→Word→List Word
 | 0,_=>[]
 | k+1,ws=>ws.take s::readFields s k (ws.drop s)

theorem readFields_exact (s:Nat) (xs:List Nat):
 readFields s xs.length (serialFields s xs)=xs.map (maskWord s) := by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   have h:(maskWord s x).length=s:=bitWord_length _ _
   change (maskWord s x++serialFields s xs).take s::readFields s xs.length ((maskWord s x++serialFields s xs).drop s)=maskWord s x::xs.map (maskWord s)
   have ht:(maskWord s x++serialFields s xs).take s=maskWord s x:=by
     simpa only[h] using (List.take_left (l₁:=maskWord s x) (l₂:=serialFields s xs))
   have hd:(maskWord s x++serialFields s xs).drop s=serialFields s xs:=by
     simpa only[h] using (List.drop_left (l₁:=maskWord s x) (l₂:=serialFields s xs))
   rw[ht,hd,ih]

-- Fixed field grouping of actual row packet (five fields). Decoder
-- recovers all fields by actual finite-bit decoding; no invented rows.
def readBitRows (s:Nat):Nat→List Word→List BitRow
 | 0,_=>[]
 | k+1,m::t::x::y::p::fs=>⟨m,bitsNat t,bitsNat x,bitsNat y,bitsNat p⟩::readBitRows s k fs
 | _,_=>[]

theorem readBitRows_exact (s:Nat) (rs:List Row) (hr:∀ x∈rowFields rs,x<2^s):
 readBitRows s rs.length ((rowFields rs).map (maskWord s))=encRows s rs := by
 induction rs with
 | nil=>rfl
 | cons r rs ih=>
   have hm:∀ k<5,r.field k<2^s:=fun k hk=>hr _ (row_mem_fields _ _ (by simp) _ hk)
   have ht:r.tag<2^s:=hm 1 (by decide)
   have hx:r.x<2^s:=hm 2 (by decide)
   have hy:r.y<2^s:=hm 3 (by decide)
   have hp:r.pivot<2^s:=hm 4 (by decide)
   have hh:=ih (fun x hx=>hr x (by simp[rowFields,hx]))
   simp[readBitRows,rowFields,encRows,enc,bitsNat_mask_exact _ _ ht,bitsNat_mask_exact _ _ hx,bitsNat_mask_exact _ _ hy,bitsNat_mask_exact _ _ hp]
   exact hh

theorem packetBitRows_exact (s:Nat) (rs:List Row) (h:∀ x∈rowFields rs,x<2^s):
 readBitRows s rs.length (readFields s (5*rs.length) (maskWord (s*(5*rs.length)) (packFields s (rowFields rs))))=encRows s rs := by
 rw[←row_fields_length,←serialFields_exact _ _ h,readFields_exact,readBitRows_exact _ _ h]

-- Goal packet has actual ref/mask pairs. Goal masks remain available
-- to unchanged target checker; traversal consumes only the real refs.
def readGoalRefs : Nat→List Word→List Nat
 | 0,_=>[]
 | k+1,j::_::fs=>bitsNat j::readGoalRefs k fs
 | _,_=>[]

theorem readGoalRefs_exact (s:Nat) (js:List Nat) (ks:CNF) (hj:js.length=ks.length)
 (h:∀ x∈goalFields js ks,x<2^s):
 readGoalRefs ks.length ((goalFields js ks).map (maskWord s))=js := by
 induction js generalizing ks with
 | nil=>cases ks <;> simp_all[goalFields,readGoalRefs]
 | cons j js ih=>
   cases ks with
   | nil=>simp at hj
   | cons k ks=>
     have h':js.length=ks.length:=by simpa using hj
     have href:=h j (by simp[goalFields])
     have hh:=ih ks h' (fun x hx=>h x (by simp[goalFields,hx]))
     simp[goalFields,readGoalRefs,bitsNat_mask_exact _ _ href,hh]

theorem packetGoalRefs_exact (s:Nat) (js:List Nat) (ks:CNF) (hj:js.length=ks.length)
 (h:∀ x∈goalFields js ks,x<2^s):
 readGoalRefs ks.length (readFields s (2*ks.length) (maskWord (s*(2*ks.length)) (packFields s (goalFields js ks))))=js := by
 rw[←goal_fields_length _ _ hj,←serialFields_exact _ _ h,readFields_exact,readGoalRefs_exact _ _ _ hj h]

theorem actual_wire_compact (L:NumLaws) (w bc lc gc cap:Nat)
 (bs:List Nat) (raw:List Row) (js:List Nat) (ks:CNF)
 (hbc:bc.size=bs.length) (hlc:lc.size=raw.length) (hgc:gc.size=ks.length) (hj:js.length=ks.length)
 (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields raw,x<2^w.size) (hg:∀ x∈goalFields js ks,x<2^w.size)
 (hcap:∀ x∈bs,x<2^cap)
 (hp:evalCode proofCode (a6 lc w (packFields w.size bs) bc (packFields w.size (rowFields raw)) cap)=1)
 (hq:evalCode goalCode (a5 gc w (packFields w.size (rowFields raw)) lc (packFields w.size (goalFields js ks)))=1):
 ∃ a:BitGoals,
 let s:=w.size
 let W:=budget s raw.length bs.length
 let nw:=carrier W
 let rs:=a.rows.map dec
 let wire:=maskWord (s*(5*raw.length)) (packFields s (rowFields raw))
 let goals:=maskWord (s*(2*ks.length)) (packFields s (goalFields js ks))
 bitsGoals (readBitRows s raw.length (readFields s (5*raw.length) wire)) []
    (readGoalRefs ks.length (readFields s (2*ks.length) goals))=some a ∧
 rs.length≤raw.length ∧ a.calls≤2*raw.length+ks.length ∧ a.expanded≤raw.length ∧
 a.charge≤((3*raw.length+ks.length)*((s+1)*raw.length)) ∧
 evalCode proofCode (a6 (carrier rs.length) nw (packFields W bs)
    (carrier bs.length) (packFields W (rowFields rs)) cap)=1 ∧
 evalCode goalCode (a5 (carrier ks.length) nw (packFields W (rowFields rs))
    (carrier rs.length) (packFields W (goalFields a.refs ks)))=1 := by
 dsimp only
 rw[packetBitRows_exact _ _ hr,packetGoalRefs_exact _ _ _ hj hg]
 exact actual_bit_compact L w bc lc gc cap bs raw js ks hbc hlc hgc hj hb hr hg hcap hp hq

#print axioms readGoalRefs_exact
#print axioms packetGoalRefs_exact
#print axioms actual_wire_compact
#print axioms bitsNat_append
#print axioms serialFields_length
#print axioms serialFields_numeric
#print axioms serialFields_exact
#print axioms readFields_exact
#print axioms equal_word_numeric
#print axioms readBitRows_exact
#print axioms packetBitRows_exact
#print axioms bitsGoals_actual
#print axioms bitsNat_mask_exact
#print axioms dec_enc
#print axioms decode_rows
#print axioms actual_bit_compact
#print axioms charge_mono
#print axioms one_charge
#print axioms two_charge
#print axioms bitVisit_actual
#print axioms eqScan_exact
#print axioms findBits_exact
#print axioms encRows_get
#print axioms resultFit_append
#print axioms fit_valid
#print axioms bitAdd_exact
end
end ATG.G2132
