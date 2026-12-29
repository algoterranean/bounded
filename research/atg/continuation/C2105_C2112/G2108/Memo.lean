import Forward
namespace ATG.G2108
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.G2084 ATG.G2092 ATG.G2100 ATG.PaperII
noncomputable section
set_option maxHeartbeats 8000000

def findRow (m:Nat) : List Row→Option Nat
 | []=>none
 | r::rs=>if r.result=m then some 0 else (findRow m rs).map (·+1)

theorem findRow_some (m:Nat) (rs:List Row) (i:Nat) (h:findRow m rs=some i) :
 i<rs.length ∧ Row.resultAt rs i=m := by
 induction rs generalizing i with
 | nil=>simp[findRow] at h
 | cons r rs ih=>
   simp only [findRow] at h
   split at h
   · rename_i he
     cases h
     exact ⟨by simp,he⟩
   · cases he:findRow m rs with
     | none=>simp[he] at h
     | some j=>
       obtain ⟨hj,hv⟩:=ih j he
       rw[he] at h
       change some (j+1)=some i at h
       have hh:=Option.some.inj h
       subst i
       exact ⟨by simpa using hj,hv⟩

theorem findRow_none (m:Nat) (rs:List Row) :
 findRow m rs=none ↔ m∉rs.map Row.result := by
 induction rs with
 | nil=>simp[findRow]
 | cons r rs ih=>
   simp only [findRow,List.map_cons,List.mem_cons,not_or]
   by_cases h:r.result=m
   · rw[if_pos h]
     simp[h]
   · rw[if_neg h]
     cases he:findRow m rs <;> simp_all [Ne.symm h]

structure MemoResult where
 ops : List Instr
 rows : List Row
 ref : Nat

def memoAdd (rs:List Row) (m:Nat) (op:Instr) (r:Row) : MemoResult :=
 match findRow m rs with
 | some i=>⟨[],rs,i⟩
 | none=>⟨[op],rs++[r],rs.length⟩

def joinMemo (a b:MemoResult) : MemoResult := ⟨a.ops++b.ops,b.rows,b.ref⟩

def MemoOK (bs:List Nat) (cap:Nat) (rs:List Row) (m:Nat) (out:MemoResult) : Prop :=
 compileOps bs cap rs out.ops=some out.rows ∧ out.ref<out.rows.length ∧
 Row.resultAt out.rows out.ref=m ∧
 ((rs.map Row.result).Nodup→(out.rows.map Row.result).Nodup)

theorem memoAdd_ok (bs:List Nat) (cap:Nat) (rs:List Row) (m:Nat) (op:Instr) (r:Row)
 (hm:r.result=m) (h:compileOps bs cap rs [op]=some (rs++[r])) :
 MemoOK bs cap rs m (memoAdd rs m op r) := by
 unfold memoAdd
 split
 · rename_i i he
   obtain ⟨hi,hv⟩:=findRow_some m rs i he
   exact ⟨rfl,hi,hv,fun h=>h⟩
 · rename_i he
   refine ⟨h,by simp,?_,?_⟩
   · unfold Row.resultAt
     rw[getD_append_last,hm]
   · intro hnd
     rw[List.map_append,List.map_cons,List.map_nil]
     apply List.pairwise_append.mpr
     refine ⟨hnd,by simp,?_⟩
     intro a ha b hb
     simp at hb
     subst b
     rw[hm]
     intro eq
     subst a
     exact (findRow_none m rs |>.mp he) ha

theorem joinMemo_ok (bs:List Nat) (cap:Nat) (rs:List Row) (a b:MemoResult) (x m:Nat)
 (ha:MemoOK bs cap rs x a) (hb:MemoOK bs cap a.rows m b) :
 MemoOK bs cap rs m (joinMemo a b) := by
 refine ⟨?_,hb.2.1,hb.2.2.1,fun h=>hb.2.2.2 (ha.2.2.2 h)⟩
 change compileOps bs cap rs (a.ops++b.ops)=some b.rows
 rw [compileOps_append,ha.1]
 exact hb.1

theorem MemoOK.length_mono {bs cap rs m out} (h:MemoOK bs cap rs m out) :
 rs.length≤out.rows.length := by
 have he:=compileOps_length bs cap rs out.rows out.ops h.1
 omega
theorem MemoOK.preserve {bs cap rs m out} (h:MemoOK bs cap rs m out)
 (i:Nat) (hi:i<rs.length) : Row.resultAt out.rows i=Row.resultAt rs i :=
 compileOps_preserve bs cap rs out.rows out.ops h.1 i hi

-- Memoized proof traversal. Check the exact target mask first to skip
-- repeated subtrees; after children, check once more because they may
-- already have proved this result as an intermediate. Never duplicate a
-- previously proved mask. The row payload is the actual canonical row.
def Tree.memo {bs cap m} (t:Tree bs cap m) (rs:List Row) : MemoResult :=
 match findRow m rs with
 | some i=>⟨[],rs,i⟩
 | none=>
   match t with
   | .premise j _ _=>memoAdd rs (bs.getD j 0) (.premise j) ⟨bs.getD j 0,0,j,0,0⟩
   | @Tree.res _ _ a b l r p _ _ =>
      let ml:=Tree.memo l rs
      let mr:=Tree.memo r ml.rows
      let endr:=memoAdd mr.rows (resolveMask a b p) (.resolution ml.ref mr.ref p)
          ⟨resolveMask a b p,1,ml.ref,mr.ref,p⟩
      joinMemo (joinMemo ml mr) endr
   | .weak t b _ _ =>
      let ms:=Tree.memo t rs
      joinMemo ms (memoAdd ms.rows b (.weaken ms.ref b) ⟨b,2,ms.ref,0,0⟩)

theorem Tree.memo_ok {bs cap m} (t:Tree bs cap m) (rs:List Row) :
 MemoOK bs cap rs m (Tree.memo t rs) := by
 induction t generalizing rs with
 | premise j hj hc=>
   rw[Tree.memo]
   split
   · rename_i i he
     obtain ⟨hi,hv⟩:=findRow_some _ _ _ he
     exact ⟨rfl,hi,hv,fun h=>h⟩
   · exact memoAdd_ok bs cap rs _ _ _ rfl (compile_premise_exact bs cap rs j hj hc)
 | @res a b l r p ha hb il ir=>
   rw[Tree.memo]
   split
   · rename_i i he
     obtain ⟨hi,hv⟩:=findRow_some _ _ _ he
     exact ⟨rfl,hi,hv,fun h=>h⟩
   · let ml:=Tree.memo l rs
     let mr:=Tree.memo r ml.rows
     have hl:MemoOK bs cap rs a ml:=il rs
     have hr:MemoOK bs cap ml.rows b mr:=ir ml.rows
     have hx:ml.ref<mr.rows.length:=Nat.lt_of_lt_of_le hl.2.1 hr.length_mono
     have hy:mr.ref<mr.rows.length:=hr.2.1
     have hma:Row.resultAt mr.rows ml.ref=a:=
       (hr.preserve ml.ref hl.2.1).trans hl.2.2.1
     have hmb:Row.resultAt mr.rows mr.ref=b:=hr.2.2.1
     have hc:=resolve_bound a b p cap l.cap_bound r.cap_bound
     have he:=compile_res_exact bs cap mr.rows ml.ref mr.ref p hx hy
       (by rw[hma];exact ha) (by rw[hmb];exact hb) (by rw[hma,hmb];exact hc)
     rw [hma,hmb] at he
     have hlast:=memoAdd_ok bs cap mr.rows _ _ _ rfl he
     exact joinMemo_ok bs cap rs _ _ b _ (joinMemo_ok bs cap rs ml mr a b hl hr) hlast
 | @weak a t b hc hw ih=>
   rw[Tree.memo]
   split
   · rename_i i he
     obtain ⟨hi,hv⟩:=findRow_some _ _ _ he
     exact ⟨rfl,hi,hv,fun h=>h⟩
   · let ms:=Tree.memo t rs
     have ht:MemoOK bs cap rs a ms:=ih rs
     have he:=compile_weak_exact bs cap ms.rows ms.ref b ht.2.1 hc
        (by rw[ht.2.2.1];exact hw)
     exact joinMemo_ok bs cap rs ms _ a b ht (memoAdd_ok bs cap ms.rows b _ _ rfl he)


structure MemoForest where
 ops : List Instr
 rows : List Row
 refs : List Nat

def Forest.memo {bs cap ks} : Forest bs cap ks→List Row→MemoForest
 | .nil,rs=>⟨[],rs,[]⟩
 | .cons t ts,rs=>
    let first:=Tree.memo t rs
    let more:=Forest.memo ts first.rows
    ⟨first.ops++more.ops,more.rows,first.ref::more.refs⟩

theorem Forest.memo_ok {bs cap ks} (fs:Forest bs cap ks) (rs:List Row) :
 let out:=Forest.memo fs rs
 compileOps bs cap rs out.ops=some out.rows ∧ out.refs.length=ks.length ∧
 ((rs.map Row.result).Nodup→(out.rows.map Row.result).Nodup) ∧
 ∀ i (hi:i<ks.length),
   out.refs.getD i 0<out.rows.length ∧ Row.resultAt out.rows (out.refs.getD i 0)=clauseMask ks[i] := by
 induction fs generalizing rs with
 | nil=>exact ⟨rfl,rfl,fun h=>h,by simp⟩
 | @cons c cs t ts ih=>
   dsimp only [Forest.memo]
   let first:=Tree.memo t rs
   let more:=Forest.memo ts first.rows
   have ht:MemoOK bs cap rs (clauseMask c) first:=Tree.memo_ok t rs
   have hf:=ih first.rows
   change compileOps bs cap first.rows more.ops=some more.rows ∧ more.refs.length=cs.length ∧
      ((first.rows.map Row.result).Nodup→(more.rows.map Row.result).Nodup) ∧
      ∀ i (hi:i<cs.length),more.refs.getD i 0<more.rows.length ∧
      Row.resultAt more.rows (more.refs.getD i 0)=clauseMask cs[i] at hf
   change compileOps bs cap rs (first.ops++more.ops)=some more.rows ∧
      (first.ref::more.refs).length=(c::cs).length ∧
      ((rs.map Row.result).Nodup→(more.rows.map Row.result).Nodup) ∧
      ∀ i (hi:i<(c::cs).length),(first.ref::more.refs).getD i 0<more.rows.length ∧
      Row.resultAt more.rows ((first.ref::more.refs).getD i 0)=clauseMask (c::cs)[i]
   refine ⟨?_,by simp[hf.2.1],fun h=>hf.2.2.1 (ht.2.2.2 h),?_⟩
   · rw[compileOps_append,ht.1]
     exact hf.1
   · intro i hi
     cases i with
     | zero=>
       simp only [List.getD_cons_zero,List.getElem_cons_zero]
       have hlen:=compileOps_length bs cap first.rows more.rows more.ops hf.1
       exact ⟨by have h:=ht.2.1;omega,(compileOps_preserve bs cap first.rows more.rows more.ops hf.1 first.ref ht.2.1).trans ht.2.2.1⟩
     | succ i=>
       simp only [List.getD_cons_succ,List.getElem_cons_succ]
       exact hf.2.2.2 i (by simpa using hi)

theorem Forest.memo_packets (A:NumLaws) {bs cap ks} (fs:Forest bs cap ks)
 (hcap:∀ x∈bs,x<2^cap) :
 let out:=Forest.memo fs []
 let w:=tapeWidth bs out.rows out.refs ks
 (out.rows.map Row.result).Nodup ∧
 compileOps bs cap [] out.ops=some out.rows ∧
 evalCode proofCode (a6 (carrier out.rows.length) w (packFields w.size bs)
    (carrier bs.length) (packFields w.size (rowFields out.rows)) cap)=1 ∧
 evalCode goalCode (a5 (carrier ks.length) w (packFields w.size (rowFields out.rows))
    (carrier out.rows.length) (packFields w.size (goalFields out.refs ks)))=1 := by
 let out:=Forest.memo fs []
 have h:=Forest.memo_ok fs []
 exact ⟨h.2.2.1 (by simp),h.1,generated_script_accepts A bs cap out.ops out.rows out.refs ks h.1 hcap h.2.1 h.2.2.2⟩


def Tree.masks {bs cap m} : Tree bs cap m→List Nat
 | .premise _ _ _=>[m]
 | .res l r _ _ _=>Tree.masks l++Tree.masks r++[m]
 | .weak t _ _ _=>Tree.masks t++[m]

theorem memoAdd_mask (rs:List Row) (m:Nat) (op:Instr) (r:Row)
 (hm:r.result=m) (x:Nat) (hx:x∈(memoAdd rs m op r).rows.map Row.result) :
 x∈rs.map Row.result ∨ x=m := by
 unfold memoAdd at hx
 split at hx
 · exact Or.inl hx
 · simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,hm] at hx
   exact hx

theorem Tree.memo_masks {bs cap m} (t:Tree bs cap m) (rs:List Row) (x:Nat)
 (hx:x∈(Tree.memo t rs).rows.map Row.result) :
 x∈rs.map Row.result ∨ x∈Tree.masks t := by
 induction t generalizing rs with
 | premise j hj hc=>
   rw[Tree.memo] at hx
   split at hx
   · exact Or.inl hx
   · simpa [Tree.masks] using memoAdd_mask rs (bs.getD j 0) (.premise j) ⟨bs.getD j 0,0,j,0,0⟩ rfl x hx
 | @res a b l r p ha hb il ir=>
   rw[Tree.memo] at hx
   split at hx
   · exact Or.inl hx
   · let ml:=Tree.memo l rs
     let mr:=Tree.memo r ml.rows
     change x∈(memoAdd mr.rows (resolveMask a b p) (.resolution ml.ref mr.ref p)
       ⟨resolveMask a b p,1,ml.ref,mr.ref,p⟩).rows.map Row.result at hx
     rcases memoAdd_mask mr.rows (resolveMask a b p) (.resolution ml.ref mr.ref p) ⟨resolveMask a b p,1,ml.ref,mr.ref,p⟩ rfl x hx with hm|he
     · rcases ir ml.rows hm with h1|h2
       · rcases il rs h1 with h3|h4
         · exact Or.inl h3
         · exact Or.inr (by simp [Tree.masks,h4])
       · exact Or.inr (by simp [Tree.masks,h2])
     · exact Or.inr (by simp [Tree.masks,he])
 | @weak a t b hc hw ih=>
   rw[Tree.memo] at hx
   split at hx
   · exact Or.inl hx
   · let ms:=Tree.memo t rs
     change x∈(memoAdd ms.rows b (.weaken ms.ref b) ⟨b,2,ms.ref,0,0⟩).rows.map Row.result at hx
     rcases memoAdd_mask ms.rows b (.weaken ms.ref b) ⟨b,2,ms.ref,0,0⟩ rfl x hx with hm|he
     · rcases ih rs hm with h1|h2
       · exact Or.inl h1
       · exact Or.inr (by simp[Tree.masks,h2])
     · exact Or.inr (by simp[Tree.masks,he])

def Forest.masks {bs cap ks} : Forest bs cap ks→List Nat
 | .nil=>[]
 | .cons t ts=>Tree.masks t++Forest.masks ts

theorem Forest.memo_masks {bs cap ks} (fs:Forest bs cap ks) (rs:List Row) (x:Nat)
 (hx:x∈(Forest.memo fs rs).rows.map Row.result) :
 x∈rs.map Row.result ∨ x∈Forest.masks fs := by
 induction fs generalizing rs with
 | nil=>exact Or.inl hx
 | cons t ts ih=>
   change x∈(Forest.memo ts (Tree.memo t rs).rows).rows.map Row.result at hx
   rcases ih (Tree.memo t rs).rows hx with h1|h2
   · rcases Tree.memo_masks t rs x h1 with h3|h4
     · exact Or.inl h3
     · exact Or.inr (by simp[Forest.masks,h4])
   · exact Or.inr (by simp[Forest.masks,h2])

-- Compactness bound by any explicit catalog covering every result mask
-- in the proof data, regardless of proof-tree duplication.
theorem nodup_subset_length (xs ys:List Nat) (hn:xs.Nodup) (h:∀ x∈xs,x∈ys) :
 xs.length≤ys.length := by
 induction xs generalizing ys with
 | nil=>simp
 | cons a xs ih=>
   have ha:=h a (by simp)
   have hnd:=List.nodup_cons.mp hn
   have hsub:∀ x∈xs,x∈ys.erase a:=by
     intro x hx
     have hne:x≠a:=fun he=>hnd.1 (he ▸ hx)
     exact (List.mem_erase_of_ne hne).mpr (h x (by simp[hx]))
   have hb:=ih (ys.erase a) hnd.2 hsub
   rw[List.length_erase_of_mem ha] at hb
   have hp:0<ys.length:=List.length_pos_of_mem ha
   simp only [List.length_cons]
   omega

theorem Forest.memo_catalog_bound {bs cap ks} (fs:Forest bs cap ks) (catalog:List Nat)
 (hcover:∀ x∈Forest.masks fs,x∈catalog) :
 (Forest.memo fs []).rows.length≤catalog.length := by
 let out:=Forest.memo fs []
 have hn: (out.rows.map Row.result).Nodup:=(Forest.memo_ok fs []).2.2.1 (by simp)
 have hs:∀ x∈out.rows.map Row.result,x∈catalog:=by
   intro x hx
   rcases Forest.memo_masks fs [] x hx with h|h
   · simp at h
   · exact hcover x h
 have hb:=nodup_subset_length (out.rows.map Row.result) catalog hn hs
 simpa using hb

-- A duplicate requested mask is served for free if already present.
theorem Tree.memo_hit {bs cap m} (t:Tree bs cap m) (rs:List Row) (i:Nat)
 (h:findRow m rs=some i) : Tree.memo t rs=⟨[],rs,i⟩ := by
 cases t <;> simp only [Tree.memo,h]

-- Structural forward and backward now admit genuinely shared (unique
-- result-mask) formed packets, generated by the checked memo algorithm.
theorem structural_backward_memo (A:NumLaws) (f:CNF) :
 ∃ fs:Forest (backBases f) (2*(formulaWidth f+2*f.flatten.length)) f,
 let out:=Forest.memo fs []
 let w:=tapeWidth (backBases f) out.rows out.refs f
 (out.rows.map Row.result).Nodup ∧
 compileOps (backBases f) (2*(formulaWidth f+2*f.flatten.length)) [] out.ops=some out.rows ∧
 evalCode proofCode (a6 (carrier out.rows.length) w (packFields w.size (backBases f))
    (carrier (backBases f).length) (packFields w.size (rowFields out.rows)) (2*(formulaWidth f+2*f.flatten.length)))=1 ∧
 evalCode goalCode (a5 (carrier f.length) w (packFields w.size (rowFields out.rows))
    (carrier out.rows.length) (packFields w.size (goalFields out.refs f)))=1 := by
 obtain ⟨fs⟩:=forest_from_derivable f (backward_all f _ (backward_base_cap f))
 exact ⟨fs,Forest.memo_packets A fs (backward_base_cap f)⟩

theorem structural_forward_memo (A:NumLaws) (f:CNF) :
 ∃ fs:Forest (forwardBases f) (2*(formulaWidth f+2*f.flatten.length))
           (shiftCNF (formulaWidth f) (structuralTarget f)),
 let ks:=shiftCNF (formulaWidth f) (structuralTarget f)
 let out:=Forest.memo fs []
 let w:=tapeWidth (forwardBases f) out.rows out.refs ks
 (out.rows.map Row.result).Nodup ∧
 compileOps (forwardBases f) (2*(formulaWidth f+2*f.flatten.length)) [] out.ops=some out.rows ∧
 evalCode proofCode (a6 (carrier out.rows.length) w (packFields w.size (forwardBases f))
    (carrier (forwardBases f).length) (packFields w.size (rowFields out.rows)) (2*(formulaWidth f+2*f.flatten.length)))=1 ∧
 evalCode goalCode (a5 (carrier ks.length) w (packFields w.size (rowFields out.rows))
    (carrier out.rows.length) (packFields w.size (goalFields out.refs ks)))=1 := by
 have hd:∀ c∈shiftCNF (formulaWidth f) (structuralTarget f),
    Derivable (forwardBases f) (2*(formulaWidth f+2*f.flatten.length)) (c.map literalIndex):=by
   intro c hc
   apply forward_all A f _ (forward_base_cap f) (Nat.le_refl _)
   rw [←structural_shift_indices f]
   exact List.mem_map.mpr ⟨c,hc,rfl⟩
 obtain ⟨fs⟩:=forest_from_derivable _ hd
 exact ⟨fs,Forest.memo_packets A fs (forward_base_cap f)⟩


theorem Tree.cast_masks {bs cap a b} (e:a=b) (t:Tree bs cap a) :
 Tree.masks (e ▸ t)=Tree.masks t := by cases e;rfl

theorem dag_row_tree (L:NumLaws) (bs:List Nat) (cap:Nat) (rs:List Row)
 (hv:validRows bs rs cap) (i:Nat) (hi:i<rs.length) :
 ∃ t:Tree bs cap (Row.resultAt rs i),∀ x∈Tree.masks t,x∈rs.map Row.result := by
 induction i using Nat.strongRecOn with
 | ind i ih=>
   let r:=rs.getD i default
   have hr:=hv i hi
   have hm:r.result∈rs.map Row.result:=by
     apply List.mem_map.mpr
     have he:r=rs[i]:=by simp [r,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
     exact ⟨rs[i],List.getElem_mem hi,congrArg Row.result he.symm⟩
   obtain ⟨hcap,hkind⟩:=hr
   rcases hkind with hbase|hres|hweak
   · have hc:bs.getD r.x 0<2^cap:=by rw[←hbase.2.2];exact hcap
     let t:=Tree.premise (bs:=bs) (cap:=cap) r.x hbase.2.1 hc
     have he:bs.getD r.x 0=Row.resultAt rs i:=hbase.2.2.symm
     refine ⟨he ▸ t,?_⟩
     rw[Tree.cast_masks]
     intro x hx
     have hx':x=bs.getD r.x 0:=by simpa[Tree.masks,t] using hx
     rw[hx',he]
     exact hm
   · obtain ⟨l,hl⟩:=ih r.x hres.2.1 (Nat.lt_trans hres.2.1 hi)
     obtain ⟨r',hr'⟩:=ih r.y hres.2.2.1 (Nat.lt_trans hres.2.2.1 hi)
     have hval:=hres.2.2.2
     have hp:=(res_code_iff L ..).mp hval
     have he:resolveMask (Row.resultAt rs r.x) (Row.resultAt rs r.y) r.pivot=Row.resultAt rs i:=
       (resolution_functional L _ _ _ _ hval).symm
     let t:=Tree.res l r' r.pivot hp.1 hp.2.1
     refine ⟨he ▸ t,?_⟩
     rw[Tree.cast_masks]
     intro x hx
     change x∈Tree.masks l++Tree.masks r'++[resolveMask (Row.resultAt rs r.x) (Row.resultAt rs r.y) r.pivot] at hx
     rcases List.mem_append.mp hx with hh|hh
     · rcases List.mem_append.mp hh with hh|hh
       · exact hl x hh
       · exact hr' x hh
     · simp at hh
       rw[hh,he]
       exact hm
   · obtain ⟨t,ht⟩:=ih r.x hweak.2.1 (Nat.lt_trans hweak.2.1 hi)
     refine ⟨Tree.weak t r.result hcap hweak.2.2,?_⟩
     intro x hx
     rcases List.mem_append.mp hx with hh|hh
     · exact ht x hh
     · simp at hh
       rw[hh]
       exact hm

theorem dag_goal_forest (L:NumLaws) (bs:List Nat) (cap:Nat) (rs:List Row)
 (hv:validRows bs rs cap) (ks:CNF) (js:List Nat)
 (hj:js.length=ks.length)
 (hgoal:∀ i (hi:i<ks.length),js.getD i 0<rs.length ∧ Row.resultAt rs (js.getD i 0)=clauseMask ks[i]) :
 ∃ fs:Forest bs cap ks,∀ x∈Forest.masks fs,x∈rs.map Row.result := by
 induction ks generalizing js with
 | nil=>exact ⟨.nil,by simp[Forest.masks]⟩
 | cons c cs ih=>
   cases js with
   | nil=>simp at hj
   | cons j js=>
     have hj':js.length=cs.length:=by simpa using hj
     have h0:=hgoal 0 (by simp)
     change j<rs.length ∧ Row.resultAt rs j=clauseMask c at h0
     obtain ⟨t,ht⟩:=dag_row_tree L bs cap rs hv j h0.1
     obtain ⟨ts,hs⟩:=ih js hj' (fun i hi=>by
       have h:=hgoal (i+1) (by simpa using hi)
       exact h)
     refine ⟨Forest.cons (h0.2 ▸ t) ts,?_⟩
     intro x hx
     change x∈Tree.masks (h0.2 ▸ t)++Forest.masks ts at hx
     rw[Tree.cast_masks] at hx
     rcases List.mem_append.mp hx with h|h
     · exact ht x h
     · exact hs x h

theorem accepted_goal_reflect (L:NumLaws) (w lc gc:Nat) (rs:List Row) (js:List Nat) (ks:CNF)
 (hlc:lc.size=rs.length) (hgc:gc.size=ks.length) (hj:js.length=ks.length)
 (hr:∀ x∈rowFields rs,x<2^w.size) (hg:∀ x∈goalFields js ks,x<2^w.size)
 (h:evalCode goalCode (a5 gc w (packFields w.size (rowFields rs)) lc (packFields w.size (goalFields js ks)))=1) :
 ∀ i (hi:i<ks.length),js.getD i 0<rs.length ∧ Row.resultAt rs (js.getD i 0)=clauseMask ks[i] := by
 have hall:=((goal_code_iff L ..).mp h).2.2
 intro i hi
 have hil:i<gc.size:=by omega
 obtain ⟨hk0,he0⟩:=goal_field_ref js ks hj i hi
 obtain ⟨hk1,he1⟩:=goal_field_mask js ks hj i hi
 have hp:=(goal_flag_iff ..).mp (hall i hil)
 rw [pack_slot_exact w _ hg _ hk0,pack_slot_exact w _ hg _ hk1,he0,he1,hlc] at hp
 obtain ⟨href,he⟩:=hp
 rw [row_pack_fields w rs hr _ 0 href (by decide)] at he
 exact ⟨href,he.symm⟩

-- Starting from actual already accepted physical packets, with exact
-- explicit input arrays, construct a shared unique-mask receipt no
-- larger in ROW COUNT than the actual original DAG. No proof-size
-- increase hidden by unfolding a shared DAG into trees.
theorem memo_compact_accepted (L:NumLaws) (w bc lc gc cap:Nat)
 (bs:List Nat) (rs:List Row) (js:List Nat) (ks:CNF)
 (hbc:bc.size=bs.length) (hlc:lc.size=rs.length) (hgc:gc.size=ks.length) (hj:js.length=ks.length)
 (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields rs,x<2^w.size) (hg:∀ x∈goalFields js ks,x<2^w.size)
 (hcap:∀ x∈bs,x<2^cap)
 (hp:evalCode proofCode (a6 lc w (packFields w.size bs) bc (packFields w.size (rowFields rs)) cap)=1)
 (hq:evalCode goalCode (a5 gc w (packFields w.size (rowFields rs)) lc (packFields w.size (goalFields js ks)))=1) :
 ∃ fs:Forest bs cap ks,
 let out:=Forest.memo fs []
 let w':=tapeWidth bs out.rows out.refs ks
 out.rows.length≤rs.length ∧ (out.rows.map Row.result).Nodup ∧
 compileOps bs cap [] out.ops=some out.rows ∧
 evalCode proofCode (a6 (carrier out.rows.length) w' (packFields w'.size bs)
    (carrier bs.length) (packFields w'.size (rowFields out.rows)) cap)=1 ∧
 evalCode goalCode (a5 (carrier ks.length) w' (packFields w'.size (rowFields out.rows))
    (carrier out.rows.length) (packFields w'.size (goalFields out.refs ks)))=1 := by
 have hv:=packed_proof_reflect L w bc lc cap bs rs hbc hlc hb hr hp
 have hgoal:=accepted_goal_reflect L w lc gc rs js ks hlc hgc hj hr hg hq
 obtain ⟨fs,hfs⟩:=dag_goal_forest L bs cap rs hv ks js hj hgoal
 have hbound:=Forest.memo_catalog_bound fs (rs.map Row.result) hfs
 rw[List.length_map] at hbound
 exact ⟨fs,hbound,Forest.memo_packets L fs hcap⟩


-- Exact finite distinct-mask catalog of an existing actual DAG.
def maskCatalog (rs:List Row) : List Nat :=
 (selectFresh [] (rs.map (fun r=>(0,r.result)))).map Prod.snd
theorem maskCatalog_cover (rs:List Row) (x:Nat) :
 x∈maskCatalog rs ↔ x∈rs.map Row.result := by
 unfold maskCatalog
 rw[selectFresh_cover]
 simp [List.map_map,Function.comp_def]
theorem maskCatalog_nodup (rs:List Row) : (maskCatalog rs).Nodup :=
 selectFresh_nodup [] _

theorem compact_from_valid_distinct (L:NumLaws) (bs:List Nat) (cap:Nat) (rs:List Row)
 (hv:validRows bs rs cap) (ks:CNF) (js:List Nat)
 (hj:js.length=ks.length)
 (hgoal:∀ i (hi:i<ks.length),js.getD i 0<rs.length ∧ Row.resultAt rs (js.getD i 0)=clauseMask ks[i])
 (hcap:∀ x∈bs,x<2^cap) :
 ∃ fs:Forest bs cap ks,
 let out:=Forest.memo fs []
 let w:=tapeWidth bs out.rows out.refs ks
 out.rows.length≤(maskCatalog rs).length ∧ out.ops.length=out.rows.length ∧
 (out.rows.map Row.result).Nodup ∧
 evalCode proofCode (a6 (carrier out.rows.length) w (packFields w.size bs)
    (carrier bs.length) (packFields w.size (rowFields out.rows)) cap)=1 ∧
 evalCode goalCode (a5 (carrier ks.length) w (packFields w.size (rowFields out.rows))
    (carrier out.rows.length) (packFields w.size (goalFields out.refs ks)))=1 := by
 obtain ⟨fs,hfs⟩:=dag_goal_forest L bs cap rs hv ks js hj hgoal
 have hbound:=Forest.memo_catalog_bound fs (maskCatalog rs) (fun x hx=>(maskCatalog_cover rs x).mpr (hfs x hx))
 have hlen:=compileOps_length bs cap [] (Forest.memo fs []).rows (Forest.memo fs []).ops (Forest.memo_ok fs []).1
 have hp:=Forest.memo_packets L fs hcap
 exact ⟨fs,hbound,(by simpa using hlen.symm),hp.1,hp.2.2⟩

#print axioms findRow_some
#print axioms findRow_none
#print axioms memoAdd_ok
#print axioms joinMemo_ok
#print axioms MemoOK.length_mono
#print axioms MemoOK.preserve
#print axioms Tree.memo_ok
#print axioms Forest.memo_ok
#print axioms Forest.memo_packets
#print axioms memoAdd_mask
#print axioms Tree.memo_masks
#print axioms Forest.memo_masks
#print axioms nodup_subset_length
#print axioms Forest.memo_catalog_bound
#print axioms Tree.memo_hit
#print axioms structural_backward_memo
#print axioms structural_forward_memo
#print axioms Tree.cast_masks
#print axioms dag_row_tree
#print axioms dag_goal_forest
#print axioms accepted_goal_reflect
#print axioms memo_compact_accepted
#print axioms maskCatalog_cover
#print axioms maskCatalog_nodup
#print axioms compact_from_valid_distinct
end
end ATG.G2108
