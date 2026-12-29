import Transport
namespace ATG.G2068
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.PaperII
noncomputable section
set_option maxHeartbeats 5000000

theorem pack_lt (w:Nat) (xs:List Nat) (h:∀ x∈xs,x<2^w) :
 packFields w xs<2^(w*xs.length) := by
 induction xs with
 | nil=>simp [packFields]
 | cons x xs ih=>
   have hx:=h x (by simp)
   have hr:=ih (fun y hy=>h y (by simp[hy]))
   have hz:packFields w xs+1≤2^(w*xs.length):=by omega
   have hmul:=Nat.mul_le_mul_left (2^w) hz
   rw [Nat.mul_add,Nat.mul_one] at hmul
   rw [packFields,List.length_cons,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(w*xs.length))]
   omega

theorem pack_trailing (w:Nat) (xs:List Nat) (h:∀ x∈xs,x<2^w):
 packFields w xs/2^(w*xs.length)=0 := Nat.div_eq_of_lt (pack_lt w xs h)

structure Row where
 result : Nat
 tag : Nat
 x : Nat
 y : Nat
 pivot : Nat
 deriving Inhabited,DecidableEq

def Row.field (r:Row) : Nat→Nat
 | 0=>r.result
 | 1=>r.tag
 | 2=>r.x
 | 3=>r.y
 | 4=>r.pivot
 | _=>0

def rowFields : List Row→List Nat
 | []=>[]
 | r::rs=>r.result::r.tag::r.x::r.y::r.pivot::rowFields rs

theorem row_fields_length (rs:List Row) : (rowFields rs).length=5*rs.length := by
 induction rs with
 | nil=>rfl
 | cons r rs ih=>simp [rowFields,ih];omega

theorem row_fields_get (rs:List Row) (i k:Nat) (hi:i<rs.length) (hk:k<5) :
 ∃ h:5*i+k<(rowFields rs).length,(rowFields rs)[5*i+k]=(rs.getD i default).field k := by
 induction rs generalizing i with
 | nil=>simp at hi
 | cons r rs ih=>
   cases i with
   | zero=>
     have h: k=0∨k=1∨k=2∨k=3∨k=4:=by omega
     rcases h with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by simp[rowFields],rfl⟩
   | succ i=>
     have hi':i<rs.length:=by simpa using hi
     obtain ⟨h,he⟩:=ih i hi'
     have eq:5*(i+1)+k=(5*i+k)+5:=by omega
     refine ⟨by simp[rowFields];omega,?_⟩
     simpa only [eq,rowFields,List.getElem_cons_succ,Nat.add_succ,Nat.add_zero,List.getD_cons_succ] using he

theorem row_pack_fields (w:Nat) (rs:List Row)
 (h:∀ x∈rowFields rs,x<2^w.size) (i k:Nat) (hi:i<rs.length) (hk:k<5) :
 row w (packFields w.size (rowFields rs)) i k=(rs.getD i default).field k := by
 obtain ⟨hh,he⟩:=row_fields_get rs i k hi hk
 unfold row
 rw [pack_slot_exact w _ h _ hh,he]

theorem base_pack_get (w:Nat) (bs:List Nat) (h:∀ x∈bs,x<2^w.size) (i:Nat) (hi:i<bs.length):
 slot w (packFields w.size bs) i=bs.getD i 0 := by
 rw [pack_slot_exact w _ h i hi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
 rfl

def Row.resultAt (rs:List Row) (i:Nat) : Nat := (rs.getD i default).result

def rowValid (bs:List Nat) (rs:List Row) (cap i:Nat) : Prop :=
 let r:=rs.getD i default
 r.result<2^cap ∧
 ((r.tag=0 ∧ r.x<bs.length ∧ r.result=bs.getD r.x 0) ∨
 (r.tag=1 ∧ r.x<i ∧ r.y<i ∧ evalCode resCode (a4 (Row.resultAt rs r.x) (Row.resultAt rs r.y) r.result r.pivot)=1) ∨
 (r.tag=2 ∧ r.x<i ∧ evalCode weakCode (a2 (Row.resultAt rs r.x) r.result)=1))

def validRows (bs:List Nat) (rs:List Row) (cap:Nat) : Prop :=
 ∀ i<rs.length,rowValid bs rs cap i

theorem local_pack_accept (L:NumLaws) (w bc cap:Nat) (bs:List Nat) (rs:List Row)
 (hbc:bc.size=bs.length) (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields rs,x<2^w.size)
 (i:Nat) (hi:i<rs.length) (hv:rowValid bs rs cap i) :
 localFlag i w (packFields w.size bs) bc (packFields w.size (rowFields rs)) cap=1 := by
 apply (local_flag_iff L ..).mpr
 let r := rs.getD i default
 have h0:=row_pack_fields w rs hr i 0 hi (by decide)
 have h1:=row_pack_fields w rs hr i 1 hi (by decide)
 have h2:=row_pack_fields w rs hr i 2 hi (by decide)
 have h3:=row_pack_fields w rs hr i 3 hi (by decide)
 have h4:=row_pack_fields w rs hr i 4 hi (by decide)
 change row w _ i 0=r.result at h0
 change row w _ i 1=r.tag at h1
 change row w _ i 2=r.x at h2
 change row w _ i 3=r.y at h3
 change row w _ i 4=r.pivot at h4
 rw [h0,h1,h2,h3,h4,hbc]
 obtain ⟨hcap,hvalid⟩:=hv
 refine ⟨Nat.div_eq_of_lt hcap,?_⟩
 rcases hvalid with hinput|hres|hweak
 · left
   rw [base_pack_get w bs hb _ hinput.2.1]
   exact hinput
 · right;left
   have hx:=row_pack_fields w rs hr r.x 0 (Nat.lt_trans hres.2.1 hi) (by decide)
   have hy:=row_pack_fields w rs hr r.y 0 (Nat.lt_trans hres.2.2.1 hi) (by decide)
   rw [hx,hy]
   exact hres
 · right;right
   have hx:=row_pack_fields w rs hr r.x 0 (Nat.lt_trans hweak.2.1 hi) (by decide)
   rw [hx]
   exact hweak

theorem packed_proof_accept (L:NumLaws) (w bc lc cap:Nat) (bs:List Nat) (rs:List Row)
 (hw:w≠0) (hbc:bc.size=bs.length) (hlc:lc.size=rs.length)
 (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields rs,x<2^w.size)
 (hcap:∀ x∈bs,x<2^cap) (hv:validRows bs rs cap) :
 evalCode proofCode (a6 lc w (packFields w.size bs) bc (packFields w.size (rowFields rs)) cap)=1 := by
 apply (proof_code_iff L ..).mpr
 refine ⟨?_,?_,hw,?_,?_⟩
 · rw [hbc];exact pack_trailing _ _ hb
 · rw [hlc,←Nat.mul_assoc, Nat.mul_comm 5 w.size,Nat.mul_assoc,←row_fields_length]
   exact pack_trailing _ _ hr
 · intro i hi
   have hil:i<bs.length:=by omega
   rw [base_pack_get w bs hb i hil]
   apply Nat.div_eq_of_lt
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hil]
   exact hcap _ (List.getElem_mem hil)
 · intro i hi
   have hil:i<rs.length:=by omega
   exact local_pack_accept L w bc cap bs rs hbc hb hr i hil (hv i hil)


def eraseMask (a p:Nat) : Nat := a ^^^ (a &&& 2^p)
def resolveMask (a b p:Nat) : Nat := eraseMask a p ||| eraseMask b (flipNum p)

theorem erase_test (a p i:Nat) :
 (eraseMask a p).testBit i=if i=p then false else a.testBit i := by
 unfold eraseMask
 rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
 by_cases h:i=p
 · subst i;simp
 · have h':p≠i:=Ne.symm h
   simp [h,h']

theorem erase_bits (a p i:Nat) : B (eraseMask a p) i=dropped a p i := by
 have he:=erase_test a p i
 have hb1:=B_bit (eraseMask a p) i
 have hb2:=B_bit a i
 unfold dropped
 by_cases h:i=p
 · rw [if_pos h]
   have ht := he.trans (if_pos h)
   have hn:B (eraseMask a p) i≠1:=fun h1=>Bool.false_ne_true (ht.symm.trans ((bit_test ..).mp h1))
   omega
 · rw [if_neg h]
   have ht := he.trans (if_neg h)
   by_cases hB:B a i=1
   · have he' : B (eraseMask a p) i=1 := (bit_test ..).mpr (ht.trans ((bit_test ..).mp hB))
     omega
   · have hn:B (eraseMask a p) i≠1:=fun h1=>hB ((bit_test ..).mpr (ht.symm.trans ((bit_test ..).mp h1)))
     omega

theorem resolve_bits (a b p i:Nat) : B (resolveMask a b p) i=resBit a b p i := by
 let x:=eraseMask a p
 let y:=eraseMask b (flipNum p)
 change B (x ||| y) i=max (dropped a p i) (dropped b (flipNum p) i)
 rw [←erase_bits a p i,←erase_bits b (flipNum p) i]
 change B (x|||y) i=max (B x i) (B y i)
 have ht : B (x|||y) i=1↔B x i=1∨B y i=1:=by
   rw [bit_test,Nat.testBit_or,Bool.or_eq_true,←bit_test,←bit_test]
 have h1:=B_bit (x|||y) i
 have h2:=B_bit x i
 have h3:=B_bit y i
 omega

theorem erase_bound (a p cap:Nat) (h:a<2^cap) : eraseMask a p<2^cap := by
 apply Nat.xor_lt_two_pow h
 exact Nat.lt_of_le_of_lt Nat.and_le_left h
theorem resolve_bound (a b p cap:Nat) (ha:a<2^cap) (hb:b<2^cap) :
 resolveMask a b p<2^cap :=
 Nat.or_lt_two_pow (erase_bound a p cap ha) (erase_bound b (flipNum p) cap hb)

theorem resolve_code_accept (L:NumLaws) (a b p:Nat)
 (ha:B a p=1) (hb:B b (flipNum p)=1) :
 evalCode resCode (a4 a b (resolveMask a b p) p)=1 := by
 apply (res_code_iff L ..).mpr
 exact ⟨ha,hb,fun i _=>resolve_bits ..⟩

theorem getD_append_left {α:Type} (rs:List α) (r d:α) (i:Nat) (hi:i<rs.length):
 (rs++[r]).getD i d=rs.getD i d := by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
theorem getD_append_last {α:Type} (rs:List α) (r d:α) :
 (rs++[r]).getD rs.length d=r := by
 rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _)]
 simp

theorem rowValid_append_old (bs:List Nat) (rs:List Row) (r:Row) (cap i:Nat)
 (hi:i<rs.length) (hv:rowValid bs rs cap i) : rowValid bs (rs++[r]) cap i := by
 unfold rowValid at *
 rw [getD_append_left rs r default i hi]
 obtain ⟨hcap,hvalid⟩:=hv
 refine ⟨hcap,?_⟩
 rcases hvalid with hbase|hres|hweak
 · exact Or.inl hbase
 · right;left
   unfold Row.resultAt at *
   rw [getD_append_left rs r default _ (Nat.lt_trans hres.2.1 hi),
       getD_append_left rs r default _ (Nat.lt_trans hres.2.2.1 hi)]
   exact hres
 · right;right
   unfold Row.resultAt at *
   rw [getD_append_left rs r default _ (Nat.lt_trans hweak.2.1 hi)]
   exact hweak

theorem validRows_append (bs:List Nat) (rs:List Row) (r:Row) (cap:Nat)
 (hv:validRows bs rs cap) (hn:rowValid bs (rs++[r]) cap rs.length) :
 validRows bs (rs++[r]) cap := by
 intro i hi
 by_cases h:i<rs.length
 · exact rowValid_append_old bs rs r cap i h (hv i h)
 · have he:i=rs.length:=by simp at hi;omega
   simpa [he] using hn

-- A compiler consumes only operations with refs; the result masks are
-- computed, not trusted. The weakening mask is explicitly supplied.
inductive Instr where
 | premise (j:Nat)
 | resolution (x y p:Nat)
 | weaken (x m:Nat)
 deriving DecidableEq

def compileOne (bs:List Nat) (rs:List Row) (cap:Nat) : Instr→Option Row
 | .premise j=>
   if j<bs.length && bs.getD j 0<2^cap then
     some ⟨bs.getD j 0,0,j,0,0⟩ else none
 | .resolution x y p=>
   let a:=Row.resultAt rs x
   let b:=Row.resultAt rs y
   if x<rs.length && y<rs.length && B a p==1 && B b (flipNum p)==1 &&
       resolveMask a b p<2^cap then some ⟨resolveMask a b p,1,x,y,p⟩ else none
 | .weaken x m=>
   if x<rs.length && m<2^cap && evalCode weakCode (a2 (Row.resultAt rs x) m)==1 then
     some ⟨m,2,x,0,0⟩ else none

theorem compileOne_valid (L:NumLaws) (bs:List Nat) (rs:List Row) (r:Row) (cap:Nat) (op:Instr)
 (h:compileOne bs rs cap op=some r) :
 rowValid bs (rs++[r]) cap rs.length := by
 unfold rowValid
 rw [getD_append_last]
 cases op with
 | premise j=>
   simp only [compileOne] at h
   split at h
   · rename_i hh
     simp at hh
     cases h
     exact ⟨hh.2,Or.inl ⟨rfl,hh.1,rfl⟩⟩
   · contradiction
 | resolution x y p=>
   simp only [compileOne] at h
   split at h
   · rename_i hh
     simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
     rcases hh with ⟨⟨⟨⟨hx,hy⟩,ha⟩,hb⟩,hc⟩
     cases h
     refine ⟨hc,Or.inr (Or.inl ⟨rfl,hx,hy,?_⟩)⟩
     unfold Row.resultAt
     rw [getD_append_left rs _ default _ hx,getD_append_left rs _ default _ hy]
     exact resolve_code_accept L _ _ _ ha hb
   · contradiction
 | weaken x m=>
   simp only [compileOne] at h
   split at h
   · rename_i hh
     simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
     rcases hh with ⟨⟨hx,hcap⟩,hw⟩
     cases h
     refine ⟨hcap,Or.inr (Or.inr ⟨rfl,hx,?_⟩)⟩
     unfold Row.resultAt
     rw [getD_append_left rs _ default _ hx]
     exact hw
   · contradiction

def compileOps (bs:List Nat) (cap:Nat) (rs:List Row) : List Instr→Option (List Row)
 | []=>some rs
 | op::ops=>
   match compileOne bs rs cap op with
   | none=>none
   | some r=>compileOps bs cap (rs++[r]) ops

theorem compileOps_valid (L:NumLaws) (bs:List Nat) (cap:Nat) (rs out:List Row) (ops:List Instr)
 (h0:validRows bs rs cap) (h:compileOps bs cap rs ops=some out) : validRows bs out cap := by
 induction ops generalizing rs with
 | nil=>simp [compileOps] at h;subst out;exact h0
 | cons op ops ih=>
   unfold compileOps at h
   split at h
   · contradiction
   · rename_i r hr
     exact ih _ (validRows_append _ _ _ _ h0 (compileOne_valid L _ _ _ _ _ hr)) h

theorem compile_script_proof_accept (L:NumLaws) (w bc lc cap:Nat) (bs:List Nat) (rs:List Row)
 (ops:List Instr) (h:compileOps bs cap [] ops=some rs)
 (hw:w≠0) (hbc:bc.size=bs.length) (hlc:lc.size=rs.length)
 (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields rs,x<2^w.size)
 (hcap:∀ x∈bs,x<2^cap) :
 evalCode proofCode (a6 lc w (packFields w.size bs) bc (packFields w.size (rowFields rs)) cap)=1 :=
 packed_proof_accept L w bc lc cap bs rs hw hbc hlc hb hr hcap
 (compileOps_valid L bs cap [] rs ops (by simp[validRows]) h)


theorem goal_field_ref (js:List Nat) (cs:CNF) (h:js.length=cs.length) (i:Nat) (hi:i<cs.length) :
 ∃ hk:2*i<(goalFields js cs).length,(goalFields js cs)[2*i]=js.getD i 0 := by
 induction cs generalizing js i with
 | nil=>simp at hi
 | cons c cs ih=>
   cases js with
   | nil=>simp at h
   | cons j js=>
     have h' : js.length=cs.length:=by simpa using h
     cases i with
     | zero=>exact ⟨by simp[goalFields],rfl⟩
     | succ i=>
       have hi':i<cs.length:=by simpa using hi
       obtain ⟨hk,he⟩:=ih js h' i hi'
       refine ⟨by simp[goalFields];omega,?_⟩
       have e:2*(i+1)=2*i+2:=by omega
       simpa only [e,goalFields,List.getElem_cons_succ,Nat.add_succ,Nat.add_zero,List.getD_cons_succ] using he

theorem packed_goal_accept (L:NumLaws) (w lc gc:Nat) (rs:List Row) (js:List Nat) (ks:CNF)
 (hw:w≠0) (hlc:lc.size=rs.length) (hgc:gc.size=ks.length) (hj:js.length=ks.length)
 (hr:∀ x∈rowFields rs,x<2^w.size) (hg:∀ x∈goalFields js ks,x<2^w.size)
 (hrefs:∀ i (hi:i<ks.length),js.getD i 0<rs.length ∧ Row.resultAt rs (js.getD i 0)=clauseMask ks[i]) :
 evalCode goalCode (a5 gc w (packFields w.size (rowFields rs)) lc (packFields w.size (goalFields js ks)))=1 := by
 apply (goal_code_iff L ..).mpr
 refine ⟨?_,hw,?_⟩
 · rw [hgc,←Nat.mul_assoc,Nat.mul_comm 2 w.size,Nat.mul_assoc,←goal_fields_length js ks hj]
   exact pack_trailing _ _ hg
 · intro i hi
   have hil:i<ks.length:=by omega
   obtain ⟨hk0,he0⟩:=goal_field_ref js ks hj i hil
   obtain ⟨hk1,he1⟩:=goal_field_mask js ks hj i hil
   apply (goal_flag_iff ..).mpr
   rw [pack_slot_exact w _ hg _ hk0,pack_slot_exact w _ hg _ hk1,he0,he1,hlc]
   obtain ⟨href,he⟩:=hrefs i hil
   refine ⟨href,?_⟩
   rw [row_pack_fields w rs hr _ 0 href (by decide)]
   exact he.symm

def carrier (n:Nat) : Nat := if n=0 then 0 else 2^(n-1)
theorem size_pow (L:NumLaws) (k:Nat) : (2^k:Nat).size=k+1 := by
 induction k with
 | zero=>exact L.size1
 | succ k ih=>
   rw [Nat.pow_succ,L.half _ (Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))]
   rw [Nat.mul_div_cancel _ (by decide : 0<2),ih]
theorem carrier_size (L:NumLaws) (n:Nat) : (carrier n).size=n := by
 unfold carrier
 split
 · simp_all[L.size0]
 · rw [size_pow L];omega
theorem carrier_nonzero (n:Nat) (h:0<n) : carrier n≠0 := by
 unfold carrier;rw [if_neg (by omega)]
 exact Nat.ne_of_gt (Nat.pow_pos (by decide))

def payWidth (xs:List Nat) : Nat := xs.foldl (fun m x=>max m x.size) 1
theorem payWidth_pos (xs:List Nat) : 0<payWidth xs :=
 Nat.lt_of_lt_of_le (by decide) (foldMax_ge_init Nat.size xs 1)
theorem paid_fields (L:NumLaws) (xs:List Nat) (x:Nat) (h:x∈xs) :
 x<2^(carrier (payWidth xs)).size := by
 rw [carrier_size L]
 exact Nat.lt_of_lt_of_le (L.upper x) (Nat.pow_le_pow_right (by decide) (foldMax_ge_mem Nat.size xs 1 h))

-- Fully generated actual physical carriers and packet widths, not
-- existence of a convenient word carrier as an extra premise.
def tapeWidth (bs:List Nat) (rs:List Row) (js:List Nat) (ks:CNF) :=
 carrier (payWidth (bs++rowFields rs++goalFields js ks))

theorem generated_script_accepts (L:NumLaws) (bs:List Nat) (cap:Nat)
 (ops:List Instr) (rs:List Row) (js:List Nat) (ks:CNF)
 (h:compileOps bs cap [] ops=some rs) (hcap:∀ x∈bs,x<2^cap)
 (hj:js.length=ks.length)
 (hrefs:∀ i (hi:i<ks.length),js.getD i 0<rs.length ∧ Row.resultAt rs (js.getD i 0)=clauseMask ks[i]) :
 let w:=tapeWidth bs rs js ks
 evalCode proofCode (a6 (carrier rs.length) w (packFields w.size bs)
     (carrier bs.length) (packFields w.size (rowFields rs)) cap)=1 ∧
 evalCode goalCode (a5 (carrier ks.length) w (packFields w.size (rowFields rs))
     (carrier rs.length) (packFields w.size (goalFields js ks)))=1 := by
 dsimp only
 let w:=tapeWidth bs rs js ks
 have hw:w≠0:=carrier_nonzero _ (payWidth_pos _)
 have hb:∀ x∈bs,x<2^w.size:=fun x hx=>paid_fields L _ _ (by simp[hx])
 have hr:∀ x∈rowFields rs,x<2^w.size:=fun x hx=>paid_fields L _ _ (by simp[hx])
 have hg:∀ x∈goalFields js ks,x<2^w.size:=fun x hx=>paid_fields L _ _ (by simp[hx])
 exact ⟨compile_script_proof_accept L w _ _ cap bs rs ops h hw (carrier_size L _) (carrier_size L _) hb hr hcap,
  packed_goal_accept L w _ _ rs js ks hw (carrier_size L _) (carrier_size L _) hj hr hg hrefs⟩


-- Actual G2020 auxiliary block, one gate per raw occurrence, with
-- the first occurrence of each clause resetting the prefix.
def markClause : List Literal→List (Bool×Bool)
 | []=>[]
 | l::ls=>(true,l.positive)::ls.map (fun l=>(false,l.positive))
def clauseFlags (f:CNF) : List (Bool×Bool) := (f.map markClause).flatten
theorem markClause_length (c:List Literal) : (markClause c).length=c.length := by
 cases c <;> simp[markClause]
theorem flags_length (f:CNF) : (clauseFlags f).length=f.flatten.length := by
 induction f with
 | nil=>rfl
 | cons c f ih=>simp[clauseFlags,markClause_length,←ih,clauseFlags]

def auxPlan (copy start:Nat) : List (Bool×Bool)→List Gate
 | []=>[]
 | (first,sign)::fs=>
   (if first then Gate.first start ⟨copy,sign⟩ else Gate.next start (start-1) ⟨copy,sign⟩)::
   auxPlan (copy+1) (start+1) fs

theorem auxPlan_length (copy start:Nat) (fs:List (Bool×Bool)) :
 (auxPlan copy start fs).length=fs.length := by
 induction fs generalizing copy start with
 | nil=>rfl
 | cons f fs ih=>cases f;simp[auxPlan,ih]
theorem auxPlan_order (copy start:Nat) (fs:List (Bool×Bool)) (h:copy<start) :
 ∀ i (hi:i<(auxPlan copy start fs).length),(auxPlan copy start fs)[i].output=start+i ∧
 ∀ j∈(auxPlan copy start fs)[i].inputs,j<start+i := by
 induction fs generalizing copy start with
 | nil=>simp[auxPlan]
 | cons f fs ih=>
   obtain ⟨first,sign⟩:=f
   intro i hi
   cases i with
   | zero=>
     cases first <;> simp [auxPlan,Gate.output,Gate.inputs] <;> omega
   | succ i=>
     have hi':i<(auxPlan (copy+1) (start+1) fs).length:=by simpa[auxPlan] using hi
     have hh:=ih (copy+1) (start+1) (by omega) i hi'
     change (auxPlan (copy+1) (start+1) fs)[i].output=start+(i+1) ∧
       ∀ j∈(auxPlan (copy+1) (start+1) fs)[i].inputs,j<start+(i+1)
     simpa only [Nat.add_assoc,Nat.add_comm i 1] using hh

def forwardPlan (f:CNF) : List Gate :=
 let n:=formulaWidth f
 let L:=f.flatten.length
 copyPlan n n f.flatten ++ auxPlan n (n+L) (clauseFlags f)

theorem forwardPlan_legal (f:CNF) :
 legalFrom (List.range (formulaWidth f)) (forwardPlan f) := by
 let n:=formulaWidth f
 let L:=f.flatten.length
 let cps:=copyPlan n n f.flatten
 let aps:=auxPlan n (n+L) (clauseFlags f)
 have hcp:cps.length=L:=copyPlan_length ..
 have hap:aps.length=L:=(auxPlan_length ..).trans (flags_length f)
 change legalFrom (List.range n) (cps++aps)
 refine ordered_gate_legal (List.range n) n (cps++aps) (by simp[PrefixLive]) ?_
 intro i hi
 by_cases h:i<cps.length
 · have hc:=copyPlan_order n n f.flatten (Nat.le_refl _) (fun l hl=>by
       obtain ⟨c,hc,hlc⟩:=List.mem_flatten.mp hl
       exact literal_lt_width hc hlc) i h
   rw [List.getElem_append_left h]
   exact hc
 · have hi':i-cps.length<aps.length:=by simp at hi;omega
   have hp:0<L:=by omega
   have ha:=auxPlan_order n (n+L) (clauseFlags f) (by omega) (i-cps.length) hi'
   rw [List.getElem_append_right (by omega : cps.length≤i)]
   have he:n+L+(i-cps.length)=n+i:=by omega
   rw [he] at ha
   exact ha

-- Actual backward first occurrence lookup; absent original vars get zero.
def firstIndex (v:Nat) : List Literal→Option Nat
 | []=>none
 | l::ls=>if l.zeroBasedName=v then some 0 else (firstIndex v ls).map (·+1)
theorem firstIndex_bound (v:Nat) (ls:List Literal) (i:Nat) (h:firstIndex v ls=some i) :
 i<ls.length := by
 induction ls generalizing i with
 | nil=>simp[firstIndex] at h
 | cons l ls ih=>
   simp only [firstIndex] at h
   split at h
   · cases h;simp
   · cases he:firstIndex v ls with
     | none=>simp[he] at h
     | some j=>
       have hj:=ih j he
       rw [he] at h
       change some (j+1)=some i at h
       have hh:=Option.some.inj h
       simp only [List.length_cons]
       omega
theorem firstIndex_name (v:Nat) (ls:List Literal) (i:Nat) (h:firstIndex v ls=some i) :
 (ls.getD i ⟨0,false⟩).zeroBasedName=v := by
 induction ls generalizing i with
 | nil=>simp[firstIndex] at h
 | cons l ls ih=>
   simp only [firstIndex] at h
   split at h
   · rename_i hh;cases h;exact hh
   · cases he:firstIndex v ls with
     | none=>simp[he] at h
     | some j=>
       have hj:=ih j he
       rw [he] at h
       change some (j+1)=some i at h
       have hh:=Option.some.inj h
       subst i
       exact hj

def backPlan (n:Nat) (ls:List Literal) (start:Nat) : Nat→List Gate
 | 0=>[]
 | count+1=>
   (match firstIndex start ls with
    | none=>Gate.zero start
    | some i=>Gate.copy start (n+i))::backPlan n ls (start+1) count

def BackLive (live:List Nat) (n L s:Nat) : Prop :=
 ∀ i,i∈live ↔ i<s ∨ n≤i ∧ i<n+2*L

theorem backLive_extend (live:List Nat) (n L s:Nat) (h:BackLive live n L s) :
 BackLive (s::live) n L (s+1) := by
 intro i
 rw [List.mem_cons,h]
 omega

theorem backPlan_legal (n:Nat) (ls:List Literal) (live:List Nat) (s count:Nat)
 (hl:BackLive live n ls.length s) (hn:s+count≤n) :
 legalFrom live (backPlan n ls s count) := by
 induction count generalizing live s with
 | zero=>trivial
 | succ count ih=>
   have hs:s<n:=by omega
   have hf:s∉live:=by
     intro hm
     have hh:=(hl s).mp hm
     omega
   have hrest:=ih (s::live) (s+1) (backLive_extend _ _ _ _ hl) (by omega)
   simp only [backPlan]
   cases he:firstIndex s ls with
   | none=>
     exact ⟨hf,(by simp [Gate.inputs]),hrest⟩
   | some i=>
     have hi:=firstIndex_bound s ls i he
     refine ⟨hf,?_,hrest⟩
     intro j hj
     simp [Gate.inputs] at hj
     subst j
     exact (hl _).mpr (Or.inr ⟨by omega,by omega⟩)

def backwardPlan (f:CNF) := backPlan (formulaWidth f) f.flatten 0 (formulaWidth f)
def targetLive (n L:Nat) : List Nat := (List.range (2*L)).map (n+·)
theorem targetLive_exact (n L:Nat) : BackLive (targetLive n L) n L 0 := by
 intro i
 simp only [targetLive,List.mem_map,List.mem_range,Nat.not_lt_zero,false_or]
 constructor
 · rintro ⟨j,hj,rfl⟩;omega
 · rintro ⟨h1,h2⟩
   exact ⟨i-n,by omega,by omega⟩
theorem backwardPlan_legal (f:CNF) :
 legalFrom (targetLive (formulaWidth f) f.flatten.length) (backwardPlan f) :=
 backPlan_legal _ _ _ _ _ (targetLive_exact (formulaWidth f) f.flatten.length) (by omega)


-- Actual G2020 directed-cycle edge receipt: resolve the two copy
-- definition implications on the shared original variable. This includes
-- singleton cycles (a=b, hence a genuine tautology) and arbitrary gaps.
def edgeBase (a x b:Nat) : List Nat :=
 [clauseMask [neg a,pos x],clauseMask [neg x,pos b]]
def edgeScript (x:Nat) : List Instr := [.premise 0,.premise 1,.resolution 0 1 (2*x+1)]

theorem flip_positive (x:Nat) : flipNum (2*x+1)=2*x := by unfold flipNum;omega
theorem mask_member (c:List Literal) (l:Literal) (h:l∈c) :
 B (clauseMask c) (literalIndex l)=1 := (bit_literal ..).mpr ⟨l,h,rfl⟩
theorem edge_left_pivot (a x:Nat) : B (clauseMask [neg a,pos x]) (2*x+1)=1 := by
 exact mask_member _ (pos x) (by simp)
theorem edge_right_pivot (x b:Nat) : B (clauseMask [neg x,pos b]) (flipNum (2*x+1))=1 := by
 rw [flip_positive]
 exact mask_member _ (neg x) (by simp)

theorem edge_result_exact (a x b:Nat) :
 resolveMask (clauseMask [neg a,pos x]) (clauseMask [neg x,pos b]) (2*x+1)
 = clauseMask [neg a,pos b] := by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [resolveMask,Nat.testBit_or,erase_test,flip_positive,clauseMask,Nat.testBit_or,
   Nat.testBit_two_pow,literalIndex,neg,pos,Bool.false_eq_true,if_false,if_true,Nat.add_zero,
   Bool.or_false]
 by_cases h1:i=2*x+1
 · subst i
   simp
   omega
 · by_cases h2:i=2*x
   · subst i
     simp
     omega
   · have h1':2*x+1≠i:=Ne.symm h1
     have h2':2*x≠i:=Ne.symm h2
     simp [h1,h2,h1',h2']

-- If original and copy names may coincide, edge_result_exact above fails
-- only if a removal literal equals surviving literal; signs differ, so
-- these exact two incoming signed implications remain valid even then.
theorem edge_script_succeeds (a x b cap:Nat)
 (ha:clauseMask [neg a,pos x]<2^cap) (hb:clauseMask [neg x,pos b]<2^cap) :
 compileOps (edgeBase a x b) cap [] (edgeScript x)=
 some [⟨clauseMask [neg a,pos x],0,0,0,0⟩,⟨clauseMask [neg x,pos b],0,1,0,0⟩,
       ⟨clauseMask [neg a,pos b],1,0,1,2*x+1⟩] := by
 have hres:=resolve_bound (clauseMask [neg a,pos x]) (clauseMask [neg x,pos b]) (2*x+1) cap ha hb
 rw [edge_result_exact] at hres
 simp only [edgeBase,edgeScript,compileOps,compileOne,List.length_cons,List.length_nil,
 List.getD_cons_zero,List.getD_cons_succ]
 simp [ha,hb,Row.resultAt,edge_left_pivot,edge_right_pivot,hres,edge_result_exact]


def edgeRows (a x b:Nat) : List Row :=
 [⟨clauseMask [neg a,pos x],0,0,0,0⟩,⟨clauseMask [neg x,pos b],0,1,0,0⟩,
       ⟨clauseMask [neg a,pos b],1,0,1,2*x+1⟩]

theorem edge_receipt_accept (L:NumLaws) (a x b cap:Nat)
 (ha:clauseMask [neg a,pos x]<2^cap) (hb:clauseMask [neg x,pos b]<2^cap) :
 let bs:=edgeBase a x b
 let rs:=edgeRows a x b
 let w:=tapeWidth bs rs [2] [[neg a,pos b]]
 evalCode proofCode (a6 (carrier 3) w (packFields w.size bs)
     (carrier 2) (packFields w.size (rowFields rs)) cap)=1 ∧
 evalCode goalCode (a5 (carrier 1) w (packFields w.size (rowFields rs))
     (carrier 3) (packFields w.size (goalFields [2] [[neg a,pos b]])))=1 := by
 exact generated_script_accepts L (edgeBase a x b) cap (edgeScript x) (edgeRows a x b)
   [2] [[neg a,pos b]] (edge_script_succeeds a x b cap ha hb) (by simp[edgeBase,ha,hb]) rfl
   (by
     intro i hi
     have h:i=0:=by simpa using hi
     subst i
     exact ⟨by simp[edgeRows],rfl⟩)


-- Exact comparison with G2020's signed-set clauses, including repeated
-- literals: filtering by signed index equals numeric erase.
theorem erase_clause_exact (c:List Literal) (p:Nat) :
 eraseMask (clauseMask c) p=clauseMask (c.filter (fun l=>literalIndex l != p)) := by
 apply Nat.eq_of_testBit_eq
 intro i
 rw [erase_test]
 by_cases hip:i=p
 · subst i
   rw [if_pos rfl]
   have hn:(clauseMask (c.filter (fun l=>literalIndex l != p))).testBit p≠true:=by
     intro hh
     obtain ⟨l,hl,he⟩:=(bit_literal ..).mp ((bit_test ..).mpr hh)
     have hx:literalIndex l≠p:=by simpa using (List.mem_filter.mp hl).2
     exact hx he
   cases ht:(clauseMask (c.filter (fun l=>literalIndex l != p))).testBit p <;> simp_all
 · rw [if_neg hip]
   have he : (clauseMask c).testBit i=true ↔ (clauseMask (c.filter (fun l=>literalIndex l != p))).testBit i=true := by
     rw [←bit_test,←bit_test,bit_literal,bit_literal]
     constructor
     · rintro ⟨l,hl,h⟩
       refine ⟨l,List.mem_filter.mpr ⟨hl,?_⟩,h⟩
       simp [h,hip]
     · rintro ⟨l,hl,h⟩
       exact ⟨l,(List.mem_filter.mp hl).1,h⟩
   cases h1:(clauseMask c).testBit i <;> cases h2:(clauseMask (c.filter (fun l=>literalIndex l != p))).testBit i <;> simp_all

theorem clauseMask_append (c d:List Literal) :
 clauseMask (c++d)=clauseMask c ||| clauseMask d := by
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_or]
 have he:(clauseMask (c++d)).testBit i=true ↔
   ((clauseMask c).testBit i || (clauseMask d).testBit i)=true:=by
   rw [Bool.or_eq_true,←bit_test,←bit_test,←bit_test,bit_literal,bit_literal,bit_literal]
   constructor
   · rintro ⟨l,hl,hh⟩
     rcases List.mem_append.mp hl with hc|hd
     · exact Or.inl ⟨l,hc,hh⟩
     · exact Or.inr ⟨l,hd,hh⟩
   · rintro (⟨l,hl,hh⟩|⟨l,hl,hh⟩)
     · exact ⟨l,List.mem_append.mpr (Or.inl hl),hh⟩
     · exact ⟨l,List.mem_append.mpr (Or.inr hl),hh⟩
 cases h1:(clauseMask (c++d)).testBit i <;>
   cases h2:((clauseMask c).testBit i || (clauseMask d).testBit i) <;> simp_all

theorem resolution_masks_exact (c d:List Literal) (p:Nat) :
 resolveMask (clauseMask c) (clauseMask d) p=
 clauseMask (c.filter (fun l=>literalIndex l != p)++d.filter (fun l=>literalIndex l != flipNum p)) := by
 rw [resolveMask,erase_clause_exact,erase_clause_exact,clauseMask_append]

theorem weakening_masks_exact (L:NumLaws) (c d:List Literal) (h:∀ l∈c,l∈d) :
 evalCode weakCode (a2 (clauseMask c) (clauseMask d))=1 := by
 apply (weak_code_iff L ..).mpr
 intro i hi hb
 obtain ⟨l,hl,he⟩:=(bit_literal ..).mp hb
 exact (bit_literal ..).mpr ⟨l,h l hl,he⟩

theorem firstIndex_least (v:Nat) (ls:List Literal) (i:Nat) (h:firstIndex v ls=some i) :
 ∀ j<i,(ls.getD j ⟨0,false⟩).zeroBasedName≠v := by
 induction ls generalizing i with
 | nil=>simp[firstIndex] at h
 | cons l ls ih=>
   simp only [firstIndex] at h
   split at h
   · cases h
     intro j hj
     omega
   · rename_i hn
     cases he:firstIndex v ls with
     | none=>simp[he] at h
     | some q=>
       rw [he] at h
       change some (q+1)=some i at h
       have hh:=Option.some.inj h
       subst i
       intro j hj
       cases j with
       | zero=>exact hn
       | succ j=>exact ih q he j (by omega)

theorem firstIndex_none (v:Nat) (ls:List Literal) :
 firstIndex v ls=none ↔ ∀ l∈ls,l.zeroBasedName≠v := by
 induction ls with
 | nil=>simp[firstIndex]
 | cons l ls ih=>
   simp only [firstIndex]
   by_cases h:l.zeroBasedName=v
   · rw [if_pos h]
     simp [h]
   · rw [if_neg h]
     cases he:firstIndex v ls <;> simp_all

#print axioms pack_lt
#print axioms pack_trailing
#print axioms row_fields_length
#print axioms row_fields_get
#print axioms row_pack_fields
#print axioms base_pack_get
#print axioms local_pack_accept
#print axioms packed_proof_accept
#print axioms erase_test
#print axioms erase_bits
#print axioms resolve_bits
#print axioms erase_bound
#print axioms resolve_bound
#print axioms resolve_code_accept
#print axioms getD_append_left
#print axioms getD_append_last
#print axioms rowValid_append_old
#print axioms validRows_append
#print axioms compileOne_valid
#print axioms compileOps_valid
#print axioms compile_script_proof_accept
#print axioms goal_field_ref
#print axioms packed_goal_accept
#print axioms size_pow
#print axioms carrier_size
#print axioms carrier_nonzero
#print axioms payWidth_pos
#print axioms paid_fields
#print axioms generated_script_accepts
#print axioms markClause_length
#print axioms flags_length
#print axioms auxPlan_length
#print axioms auxPlan_order
#print axioms forwardPlan_legal
#print axioms firstIndex_bound
#print axioms firstIndex_name
#print axioms backLive_extend
#print axioms backPlan_legal
#print axioms targetLive_exact
#print axioms backwardPlan_legal
#print axioms flip_positive
#print axioms mask_member
#print axioms edge_left_pivot
#print axioms edge_right_pivot
#print axioms edge_result_exact
#print axioms edge_script_succeeds
#print axioms edge_receipt_accept
#print axioms erase_clause_exact
#print axioms clauseMask_append
#print axioms resolution_masks_exact
#print axioms weakening_masks_exact
#print axioms firstIndex_least
#print axioms firstIndex_none
end
end ATG.G2068
