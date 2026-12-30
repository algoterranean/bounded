import Compile
namespace ATG.G2076
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.PaperII
noncomputable section
set_option maxHeartbeats 5000000

-- Signed-mask derivations with exact computed output and actual membership
-- and weakening guards. A tree is proof data, not a semantic truth oracle.
inductive Tree (bs:List Nat) (cap:Nat) : Nat→Type
 | premise (j:Nat) (hj:j<bs.length) (hc:bs.getD j 0<2^cap) : Tree bs cap (bs.getD j 0)
 | res {a b:Nat} (left:Tree bs cap a) (right:Tree bs cap b) (p:Nat)
    (ha:B a p=1) (hb:B b (flipNum p)=1) : Tree bs cap (resolveMask a b p)
 | weak {a:Nat} (src:Tree bs cap a) (b:Nat) (hc:b<2^cap)
    (hw:evalCode weakCode (a2 a b)=1) : Tree bs cap b

def Tree.code {bs cap m} : Tree bs cap m→Nat→List Instr
 | .premise j _ _,_=>[.premise j]
 | .res l r p _ _,start=>
   let lc:=l.code start
   let rc:=r.code (start+lc.length)
   lc++rc++[.resolution (start+lc.length-1) (start+lc.length+rc.length-1) p]
 | .weak t b _ _,start=>
   let tc:=t.code start
   tc++[.weaken (start+tc.length-1) b]

theorem Tree.code_pos {bs cap m} (t:Tree bs cap m) (start:Nat) : 0<(t.code start).length := by
 cases t <;> simp [Tree.code] <;> omega

theorem Tree.cap_bound {bs cap m} (t:Tree bs cap m) : m<2^cap := by
 induction t with
 | premise j hj hc=>exact hc
 | res l r p ha hb hl hr=>exact resolve_bound _ _ _ _ hl hr
 | weak t b hc hw ih=>exact hc

theorem compileOps_append (bs:List Nat) (cap:Nat) (rs:List Row) (ops more:List Instr) :
 compileOps bs cap rs (ops++more)=
 (compileOps bs cap rs ops).bind (fun out=>compileOps bs cap out more) := by
 induction ops generalizing rs with
 | nil=>rfl
 | cons op ops ih=>
   simp only [List.cons_append,compileOps]
   cases he:compileOne bs rs cap op
   · rfl
   · exact ih _

theorem compileOps_shape (bs:List Nat) (cap:Nat) (rs out:List Row) (ops:List Instr)
 (h:compileOps bs cap rs ops=some out) :
 ∃ tail:List Row,out=rs++tail ∧ tail.length=ops.length := by
 induction ops generalizing rs with
 | nil=>
   simp [compileOps] at h
   subst out
   exact ⟨[],by simp⟩
 | cons op ops ih=>
   simp only [compileOps] at h
   split at h
   · contradiction
   · rename_i r hr
     obtain ⟨tail,he,hl⟩:=ih _ h
     exact ⟨r::tail,by simp[he],by simp[hl]⟩

theorem compileOps_length (bs:List Nat) (cap:Nat) (rs out:List Row) (ops:List Instr)
 (h:compileOps bs cap rs ops=some out) : out.length=rs.length+ops.length := by
 obtain ⟨tail,rfl,hl⟩:=compileOps_shape bs cap rs out ops h
 simp[hl]

theorem compileOps_preserve (bs:List Nat) (cap:Nat) (rs out:List Row) (ops:List Instr)
 (h:compileOps bs cap rs ops=some out) (i:Nat) (hi:i<rs.length) :
 Row.resultAt out i=Row.resultAt rs i := by
 obtain ⟨tail,rfl,_⟩:=compileOps_shape bs cap rs out ops h
 unfold Row.resultAt
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem compile_premise_exact (bs:List Nat) (cap:Nat) (rs:List Row) (j:Nat)
 (hj:j<bs.length) (hc:bs.getD j 0<2^cap) :
 compileOps bs cap rs [.premise j]=some (rs++[⟨bs.getD j 0,0,j,0,0⟩]) := by
 have hc' : bs[j]<2^cap := by simpa [List.getD_eq_getElem?_getD,hj] using hc
 simp [compileOps,compileOne,hj,hc']

theorem compile_res_exact (bs:List Nat) (cap:Nat) (rs:List Row) (x y p:Nat)
 (hx:x<rs.length) (hy:y<rs.length)
 (ha:B (Row.resultAt rs x) p=1) (hb:B (Row.resultAt rs y) (flipNum p)=1)
 (hc:resolveMask (Row.resultAt rs x) (Row.resultAt rs y) p<2^cap) :
 compileOps bs cap rs [.resolution x y p]=some (rs++[⟨resolveMask (Row.resultAt rs x) (Row.resultAt rs y) p,1,x,y,p⟩]) := by
 simp [compileOps,compileOne,hx,hy,ha,hb,hc]

theorem compile_weak_exact (bs:List Nat) (cap:Nat) (rs:List Row) (x m:Nat)
 (hx:x<rs.length) (hc:m<2^cap) (hw:evalCode weakCode (a2 (Row.resultAt rs x) m)=1) :
 compileOps bs cap rs [.weaken x m]=some (rs++[⟨m,2,x,0,0⟩]) := by
 simp [compileOps,compileOne,hx,hc,hw]

-- Explicit proof-tree compiler succeeds at every original paid prefix
-- and its final row is exactly the indexed mask of the proof tree.
theorem Tree.emit {bs cap m} (t:Tree bs cap m) (rs:List Row) :
 ∃ out:List Row,compileOps bs cap rs (t.code rs.length)=some out ∧
 Row.resultAt out (out.length-1)=m := by
 induction t generalizing rs with
 | premise j hj hc=>
   let r:Row:=⟨bs.getD j 0,0,j,0,0⟩
   refine ⟨rs++[r],compile_premise_exact bs cap rs j hj hc,?_⟩
   simp [Row.resultAt,getD_append_last,r]
 | @res a b l r p ha hb il ir=>
   obtain ⟨left,hl,mla⟩:=il rs
   have hlenl:=compileOps_length bs cap rs left _ hl
   have hpl:=l.code_pos rs.length
   obtain ⟨right,hr,mrb⟩:=ir left
   have hlenr:=compileOps_length bs cap left right _ hr
   have hpr:=r.code_pos left.length
   have hli:left.length-1<left.length:=by omega
   have hri:right.length-1<right.length:=by omega
   have hli':left.length-1<right.length:=by omega
   have mha:Row.resultAt right (left.length-1)=a:=(compileOps_preserve bs cap left right _ hr _ hli).trans mla
   let resrow:Row:=⟨resolveMask a b p,1,left.length-1,right.length-1,p⟩
   have hs:=compile_res_exact bs cap right (left.length-1) (right.length-1) p hli' hri
       (by rw[mha];exact ha) (by rw[mrb];exact hb) (by rw[mha,mrb];exact resolve_bound _ _ _ _ l.cap_bound r.cap_bound)
   rw [mha,mrb] at hs
   refine ⟨right++[resrow],?_,?_⟩
   · simp only [Tree.code]
     rw [compileOps_append,compileOps_append,hl]
     simp only [Option.bind_some]
     rw [←hlenl,hr]
     simp only [Option.bind_some]
     rw [←hlenr]
     exact hs
   · simp [Row.resultAt,getD_append_last,resrow]
 | @weak a t b hc hw ih=>
   obtain ⟨left,hl,ml⟩:=ih rs
   have hlen:=compileOps_length bs cap rs left _ hl
   have hp:=t.code_pos rs.length
   have hi:left.length-1<left.length:=by omega
   let r:Row:=⟨b,2,left.length-1,0,0⟩
   have hs:=compile_weak_exact bs cap left (left.length-1) b hi hc (by rw[ml];exact hw)
   refine ⟨left++[r],?_,?_⟩
   · simp only [Tree.code]
     rw [compileOps_append,hl]
     simp only [Option.bind_some]
     rw [←hlen]
     exact hs
   · simp [Row.resultAt,getD_append_last,r]


inductive Forest (bs:List Nat) (cap:Nat) : CNF→Type
 | nil : Forest bs cap []
 | cons {c:List Literal} {cs:CNF} (t:Tree bs cap (clauseMask c)) (ts:Forest bs cap cs) :
      Forest bs cap (c::cs)

def Forest.code {bs cap ks} : Forest bs cap ks→Nat→List Instr
 | .nil,_=>[]
 | .cons t ts,start=>t.code start++ts.code (start+(t.code start).length)

def Forest.refs {bs cap ks} : Forest bs cap ks→Nat→List Nat
 | .nil,_=>[]
 | .cons t ts,start=>
   let next:=start+(t.code start).length
   (next-1)::ts.refs next

theorem Forest.refs_length {bs cap ks} (fs:Forest bs cap ks) (start:Nat) :
 (fs.refs start).length=ks.length := by
 induction fs generalizing start with
 | nil=>rfl
 | cons t ts ih=>simp [Forest.refs,ih]

theorem Forest.emit {bs cap ks} (fs:Forest bs cap ks) (rs:List Row) :
 ∃ out:List Row,compileOps bs cap rs (fs.code rs.length)=some out ∧
 ∀ i (hi:i<ks.length),
   (fs.refs rs.length).getD i 0<out.length ∧
   Row.resultAt out ((fs.refs rs.length).getD i 0)=clauseMask ks[i] := by
 induction fs generalizing rs with
 | nil=>
   exact ⟨rs,rfl,by simp⟩
 | @cons c cs t ts ih=>
   obtain ⟨left,hl,ml⟩:=t.emit rs
   have hlen:=compileOps_length bs cap rs left _ hl
   have hp:=t.code_pos rs.length
   have hli:left.length-1<left.length:=by omega
   obtain ⟨out,hr,hm⟩:=ih left
   have hlen':=compileOps_length bs cap left out _ hr
   refine ⟨out,?_,?_⟩
   · simp only [Forest.code,compileOps_append,hl,Option.bind_some]
     rw [←hlen]
     exact hr
   · intro i hi
     cases i with
     | zero=>
       simp only [Forest.refs,List.getD_cons_zero,List.getElem_cons_zero]
       rw [←hlen]
       exact ⟨by omega,(compileOps_preserve bs cap left out _ hr _ hli).trans ml⟩
     | succ i=>
       have hi':i<cs.length:=by simpa using hi
       simp only [Forest.refs,List.getD_cons_succ,List.getElem_cons_succ]
       rw [←hlen]
       exact hm i hi'

theorem Forest.actual_packets (L:NumLaws) {bs cap ks} (fs:Forest bs cap ks)
 (hcap:∀ x∈bs,x<2^cap) :
 ∃ rs:List Row,
  let w:=tapeWidth bs rs (fs.refs 0) ks
  compileOps bs cap [] (fs.code 0)=some rs ∧
  evalCode proofCode (a6 (carrier rs.length) w (packFields w.size bs)
       (carrier bs.length) (packFields w.size (rowFields rs)) cap)=1 ∧
  evalCode goalCode (a5 (carrier ks.length) w (packFields w.size (rowFields rs))
       (carrier rs.length) (packFields w.size (goalFields (fs.refs 0) ks)))=1 := by
 obtain ⟨out,he,hg⟩:=fs.emit []
 exact ⟨out,he,generated_script_accepts L bs cap (fs.code 0) out (fs.refs 0) ks he hcap (fs.refs_length 0) hg⟩


def idxMask : List Nat→Nat
 | []=>0
 | i::is=>2^i ||| idxMask is

theorem idxMask_member (xs:List Nat) (i:Nat) :
 B (idxMask xs) i=1 ↔ i∈xs := by
 rw [bit_test]
 induction xs with
 | nil=>simp[idxMask]
 | cons x xs ih=>
   rw [idxMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
   simp[eq_comm]
theorem idxMask_ext (xs ys:List Nat) (h:∀ i,i∈xs↔i∈ys) : idxMask xs=idxMask ys := by
 apply Nat.eq_of_testBit_eq
 intro i
 have hh : (idxMask xs).testBit i=true↔(idxMask ys).testBit i=true:=by
   rw [←bit_test,←bit_test,idxMask_member,idxMask_member,h]
 cases hx:(idxMask xs).testBit i <;> cases hy:(idxMask ys).testBit i <;> simp_all
theorem idxMask_clause (c:List Literal) : idxMask (c.map literalIndex)=clauseMask c := by
 induction c with
 | nil=>rfl
 | cons l c ih=>simp [idxMask,clauseMask,ih]
theorem idxMask_erase (xs:List Nat) (p:Nat) :
 eraseMask (idxMask xs) p=idxMask (xs.filter (·!=p)) := by
 apply Nat.eq_of_testBit_eq
 intro i
 rw [erase_test]
 by_cases h:i=p
 · subst i;rw [if_pos rfl]
   have hn:(idxMask (xs.filter (·!=p))).testBit p≠true:=by
     intro ht
     have hm: p∈xs.filter (·!=p):=(idxMask_member ..).mp ((bit_test ..).mpr ht)
     simp at hm
   cases ht:(idxMask (xs.filter (·!=p))).testBit p <;> simp_all
 · rw [if_neg h]
   have hh:(idxMask xs).testBit i=true↔(idxMask (xs.filter (·!=p))).testBit i=true:=by
     rw [←bit_test,←bit_test,idxMask_member,idxMask_member]
     simp[h]
   cases hx:(idxMask xs).testBit i <;> cases hy:(idxMask (xs.filter (·!=p))).testBit i <;> simp_all
theorem idxMask_append (xs ys:List Nat) : idxMask (xs++ys)=idxMask xs ||| idxMask ys := by
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_or]
 have hh:(idxMask (xs++ys)).testBit i=true↔((idxMask xs).testBit i || (idxMask ys).testBit i)=true:=by
   rw [Bool.or_eq_true,←bit_test,←bit_test,←bit_test,idxMask_member,idxMask_member,idxMask_member,List.mem_append]
 cases h1:(idxMask (xs++ys)).testBit i <;> cases h2:((idxMask xs).testBit i || (idxMask ys).testBit i) <;> simp_all
theorem idxMask_res (xs ys:List Nat) (p:Nat) :
 resolveMask (idxMask xs) (idxMask ys) p=idxMask (xs.filter (·!=p)++ys.filter (·!=flipNum p)) := by
 rw [resolveMask,idxMask_erase,idxMask_erase,idxMask_append]
theorem idxMask_weak (L:NumLaws) (xs ys:List Nat) (h:∀ i∈xs,i∈ys) :
 evalCode weakCode (a2 (idxMask xs) (idxMask ys))=1 := by
 apply (weak_code_iff L ..).mpr
 intro i hi hb
 exact (idxMask_member ..).mpr (h _ ((idxMask_member ..).mp hb))

def Derivable (bs:List Nat) (cap:Nat) (xs:List Nat) : Prop := Nonempty (Tree bs cap (idxMask xs))
theorem derive_base (bs:List Nat) (cap:Nat) (xs:List Nat) (hm:idxMask xs∈bs)
 (hc:idxMask xs<2^cap) : Derivable bs cap xs := by
 obtain ⟨i,hi,he⟩:=List.getElem_of_mem hm
 have he':bs.getD i 0=idxMask xs:=by simpa [List.getD_eq_getElem?_getD,hi] using he
 have ht:bs.getD i 0<2^cap:=he' ▸ hc
 exact ⟨he' ▸ Tree.premise i hi ht⟩
theorem derive_reorder {bs cap xs ys} (hx:Derivable bs cap xs) (h:∀ i,i∈xs↔i∈ys) :
 Derivable bs cap ys := by
 obtain ⟨t⟩:=hx
 exact ⟨idxMask_ext xs ys h ▸ t⟩
theorem derive_res {bs cap xs ys} (hx:Derivable bs cap xs) (hy:Derivable bs cap ys) (p:Nat)
 (hp:p∈xs) (hq:flipNum p∈ys) :
 Derivable bs cap (xs.filter (·!=p)++ys.filter (·!=flipNum p)) := by
 obtain ⟨t⟩:=hx
 obtain ⟨u⟩:=hy
 exact ⟨idxMask_res xs ys p ▸ Tree.res t u p ((idxMask_member ..).mpr hp) ((idxMask_member ..).mpr hq)⟩
theorem derive_weak (L:NumLaws) {bs cap xs ys} (hx:Derivable bs cap xs)
 (hs:∀ i∈xs,i∈ys) (hc:idxMask ys<2^cap) : Derivable bs cap ys := by
 obtain ⟨t⟩:=hx
 exact ⟨Tree.weak t _ hc (idxMask_weak L xs ys hs)⟩

theorem flip_involutive (p:Nat) : flipNum (flipNum p)=p := by unfold flipNum;omega
theorem flip_neq (p:Nat) : flipNum p≠p := by unfold flipNum;omega

theorem filter_append_end (ls:List Nat) (p:Nat) (h:p∉ls) :
 (ls++[p]).filter (·!=p)=ls := by
 induction ls with
 | nil=>simp
 | cons l ls ih=>
   have hn:l≠p:=by intro h';apply h;simp[h']
   have hl:p∉ls:=fun hh=>h (by simp[hh])
   simp[hn,ih hl,List.filter_append]

-- Accumulate an actual chain clause and eliminate the previous auxiliary.
-- The auxiliary index is fresh relative to the accumulated actual literals.
theorem chain_step {bs cap ls p l q} (hx:Derivable bs cap (ls++[p]))
 (hy:Derivable bs cap [flipNum p,l,q]) (hp:p∉ls)
 (hl:l≠flipNum p) (hq:q≠flipNum p) : Derivable bs cap (ls++[l,q]) := by
 have h:=derive_res hx hy p (by simp) (by simp)
 rw [filter_append_end ls p hp] at h
 simpa [hl,hq] using h

theorem chain_end {bs cap ls p} (hx:Derivable bs cap (ls++[p]))
 (hy:Derivable bs cap [flipNum p]) (hp:p∉ls) : Derivable bs cap ls := by
 have h:=derive_res hx hy p (by simp) (by simp)
 rw [filter_append_end ls p hp] at h
 simpa using h

-- Actual chain receipt, arbitrary length.  The source list of next
-- literal/prefix pairs is in clause order, as emitted by D2010.
def chainSuffix : Nat→List (Nat×Nat)→List (List Nat)
 | _,[]=>[]
 | p,(l,q)::rest=>[flipNum p,l,q]::chainSuffix q rest

def finalAux : Nat→List (Nat×Nat)→Nat
 | p,[]=>p
 | _,(_,q)::rest=>finalAux q rest

def litSeq (xs:List (Nat×Nat)) : List Nat := xs.map Prod.fst

theorem chain_fold {bs cap} (ls:List Nat) (p:Nat) (rest:List (Nat×Nat))
 (hx:Derivable bs cap (ls++[p]))
 (hbase:∀ c∈chainSuffix p rest,Derivable bs cap c)
 (hfresh:∀ i∈p::rest.map Prod.snd,i∉ls++litSeq rest ∧ flipNum i∉ls++litSeq rest)
 (hdis:∀ i∈p::rest.map Prod.snd,∀ j∈p::rest.map Prod.snd,j≠flipNum i) :
 Derivable bs cap ((ls++litSeq rest)++[finalAux p rest]) := by
 induction rest generalizing ls p with
 | nil=>simpa[litSeq,finalAux] using hx
 | cons z rest ih=>
   obtain ⟨l,q⟩:=z
   have hf:=hfresh p (by simp)
   have hpn:p∉ls:=fun hm=>hf.1 (List.mem_append.mpr (Or.inl hm))
   have hln:l≠flipNum p:=fun h=>hf.2 (List.mem_append.mpr (Or.inr (by simp[litSeq,h])))
   have hqn:=hdis p (by simp) q (by simp)
   have hs:Derivable bs cap ((ls++[l])++[q]):=by
     simpa[List.append_assoc] using chain_step hx (hbase _ (by simp[chainSuffix])) hpn hln hqn
   have hrest (c:List Nat) (hc:c∈chainSuffix q rest) := hbase c (by simp[chainSuffix,hc])
   have hh (i:Nat) (hi:i∈q::rest.map Prod.snd) :
       i∉(ls++[l])++litSeq rest ∧ flipNum i∉(ls++[l])++litSeq rest := by
     have he:=hfresh i (by simp at hi ⊢;exact Or.inr hi)
     simpa [litSeq,List.append_assoc] using he
   have hd (i:Nat) (hi:i∈q::rest.map Prod.snd) (j:Nat) (hj:j∈q::rest.map Prod.snd) : j≠flipNum i :=
      hdis i (by simp at hi ⊢;exact Or.inr hi) j (by simp at hj ⊢;exact Or.inr hj)
   have hr:=ih (ls++[l]) q hs hrest hh hd
   simpa [litSeq,finalAux,List.append_assoc] using hr

theorem finalAux_mem (p:Nat) (rest:List (Nat×Nat)) :
 finalAux p rest∈p::rest.map Prod.snd := by
 induction rest generalizing p with
 | nil=>simp[finalAux]
 | cons z rest ih=>
   obtain ⟨l,q⟩:=z
   have h:=ih q
   simpa [finalAux] using (List.mem_cons.mpr (Or.inr h) :
     finalAux q rest∈p::q::rest.map Prod.snd)

theorem backward_chain_receipt {bs cap} (l p:Nat) (rest:List (Nat×Nat))
 (hstart:Derivable bs cap [l,p])
 (hbase:∀ c∈chainSuffix p rest,Derivable bs cap c)
 (hend:Derivable bs cap [flipNum (finalAux p rest)])
 (hfresh:∀ i∈p::rest.map Prod.snd,i∉[l]++litSeq rest ∧ flipNum i∉[l]++litSeq rest)
 (hdis:∀ i∈p::rest.map Prod.snd,∀ j∈p::rest.map Prod.snd,j≠flipNum i) :
 Derivable bs cap (l::litSeq rest) := by
 have h:=chain_fold [l] p rest hstart hbase hfresh hdis
 exact chain_end h hend (hfresh _ (finalAux_mem p rest)).1

-- Binary implications along an actual directed copy cycle path.
-- Positive indices of different variables are distinct and have even
-- complements, hence these two signed literals survive every pivot.
theorem implication_compose {bs cap a b c}
 (hab:Derivable bs cap [flipNum a,b]) (hbc:Derivable bs cap [flipNum b,c])
 (h1:flipNum a≠b) (h2:c≠flipNum b) : Derivable bs cap [flipNum a,c] := by
 have h:=derive_res hab hbc b (by simp) (by simp)
 simpa [h1,h2] using h

def pathEdges : Nat→List Nat→List (List Nat)
 | _,[]=>[]
 | a,b::rest=>[flipNum a,b]::pathEdges b rest
def pathLast : Nat→List Nat→Nat
 | a,[]=>a
 | _,b::rest=>pathLast b rest

theorem pathLast_mem (a:Nat) (rest:List Nat) : pathLast a rest∈a::rest := by
 induction rest generalizing a with
 | nil=>simp[pathLast]
 | cons b rest ih=>
   exact List.mem_cons.mpr (Or.inr (ih b))

theorem implication_path {bs cap} (a b:Nat) (rest:List Nat)
 (hbase:∀ c∈pathEdges a (b::rest),Derivable bs cap c)
 (hpos:∀ i∈a::b::rest,∀ j∈a::b::rest,j≠flipNum i) :
 Derivable bs cap [flipNum a,pathLast b rest] := by
 induction rest generalizing a b with
 | nil=>simpa [pathLast] using hbase [flipNum a,b] (by simp[pathEdges])
 | cons c rest ih=>
   have hab:=hbase [flipNum a,b] (by simp[pathEdges])
   have hbc:=ih b c (fun d hd=>hbase d (List.mem_cons.mpr (Or.inr hd)))
        (fun i hi j hj=>hpos i (by simp at hi ⊢;exact Or.inr hi) j (by simp at hj ⊢;exact Or.inr hj))
   have h1:flipNum a≠b:=Ne.symm (hpos a (by simp) b (by simp))
   have h2:pathLast c rest≠flipNum b:=hpos b (by simp) _ (by
     have h:=pathLast_mem c rest
     simp at h ⊢
     exact Or.inr (Or.inr h))
   exact implication_compose hab hbc h1 h2


-- Actual simultaneous signed substitution in G2020: pick each distinct
-- original signed literal once, not each syntactic occurrence. Target
-- copies may then be added by weakening. The same theorem handles
-- backward substitution into repeated original literals.
theorem substitute_all {bs cap} (old added:List Nat) (rules:List (Nat×Nat))
 (hsrc:Derivable bs cap (old++added))
 (hcover:∀ i,i∈old↔i∈rules.map Prod.fst)
 (hnodup:(rules.map Prod.fst).Nodup)
 (hadded:∀ i∈added,i∉old)
 (hdis:∀ r∈rules,r.2∉old ∧ r.2≠flipNum r.1)
 (hproof:∀ r∈rules,Derivable bs cap [flipNum r.1,r.2]) :
 Derivable bs cap (added++rules.map Prod.snd) := by
 induction rules generalizing old added with
 | nil=>
   have he:old=[]:=by
     cases old with
     | nil=>rfl
     | cons o os=>have h:=hcover o; simp at h
   simpa [he] using hsrc
 | cons r rules ih=>
   obtain ⟨p,q⟩:=r
   have hp:p∈old:=(hcover p).mpr (by simp)
   have hq:=hdis (p,q) (by simp)
   have hres:=derive_res hsrc (hproof (p,q) (by simp)) p (by simp[hp]) (by simp)
   let old':=old.filter (·!=p)
   let added':=added++[q]
   have hnext:Derivable bs cap (old'++added'):=by
     apply derive_reorder hres
     intro i
     have hn:∀ j∈added,j≠p:=fun j hj h=>hadded j hj (h ▸ hp)
     have hfilter:added.filter (·!=p)=added:=List.filter_eq_self.mpr (fun j hj=>by simp[hn j hj])
     simp [List.filter_append,hfilter,hq.2,old',added',List.append_assoc]
   have hnd:=List.nodup_cons.mp (show (p::rules.map Prod.fst).Nodup from hnodup)
   have hc (i:Nat):i∈old'↔i∈rules.map Prod.fst:=by
     simp only [old',List.mem_filter,bne_iff_ne,beq_iff_eq,hcover,List.map_cons,List.mem_cons]
     constructor
     · rintro ⟨h,hne⟩
       exact h.resolve_left hne
     · intro h
       exact ⟨Or.inr h,fun he=>hnd.1 (he ▸ h)⟩
   have had (i:Nat) (hi:i∈added') : i∉old':=by
     intro hm
     have hmold: i∈old:=(List.mem_filter.mp hm).1
     rcases List.mem_append.mp hi with ha|hq'
     · exact hadded i ha hmold
     · simp at hq'
       subst i
       exact hq.1 hmold
   have hd (r:Nat×Nat) (hr:r∈rules):r.2∉old' ∧ r.2≠flipNum r.1:=by
     have h:=hdis r (by simp[hr])
     exact ⟨fun hm=>h.1 ((List.mem_filter.mp hm).1),h.2⟩
   have hfinal:=ih old' added' hnext hc hnd.2 had hd (fun r hr=>hproof r (by simp[hr]))
   simpa [added',List.append_assoc] using hfinal

theorem substitute_from_empty {bs cap old} {rules:List (Nat×Nat)}
 (hsrc:Derivable bs cap old) (hcover:∀ i,i∈old↔i∈rules.map Prod.fst)
 (hnodup:(rules.map Prod.fst).Nodup)
 (hdis:∀ r∈rules,r.2∉old ∧ r.2≠flipNum r.1)
 (hproof:∀ r∈rules,Derivable bs cap [flipNum r.1,r.2]) :
 Derivable bs cap (rules.map Prod.snd) :=
 substitute_all old [] rules (by simpa using hsrc) hcover hnodup (by simp) hdis hproof

theorem terminal_unit {bs cap xs} {rules:List (Nat×Nat)} (z:Nat) (hsrc:Derivable bs cap xs)
 (hne:xs≠[]) (hcover:∀ i,i∈xs↔i∈rules.map Prod.fst) (hnd:(rules.map Prod.fst).Nodup)
 (hf:z∉xs) (hr:∀ r∈rules,r.2=z ∧ z≠flipNum r.1)
 (hproof:∀ r∈rules,Derivable bs cap [flipNum r.1,r.2]) :
 Derivable bs cap [z] := by
 have hd:=substitute_from_empty hsrc hcover hnd (fun r h=>by
    have h' := hr r h
    rw [h'.1]
    exact ⟨hf,h'.2⟩) hproof
 have hex:rules≠[]:=by
   intro h
   apply hne
   cases xs with
   | nil=>rfl
   | cons x xs=>
     have hh: x∈rules.map Prod.fst:=(hcover x).mp (by simp)
     simp [h] at hh
 apply derive_reorder hd
 intro i
 rw [List.mem_map,List.mem_singleton]
 constructor
 · rintro ⟨r,hm,he⟩
   exact he.symm.trans (hr r hm).1
 · intro hi
   cases rules with
   | nil=>contradiction
   | cons r rules=>exact ⟨r,by simp,(hr r (by simp)).1.trans hi.symm⟩


theorem prefix_falsity_path {bs cap} (a b t:Nat) (rest:List Nat)
 (hbase:∀ c∈pathEdges a (b::rest),Derivable bs cap c)
 (hpos:∀ i∈a::b::rest,∀ j∈a::b::rest,j≠flipNum i)
 (hterminal:Derivable bs cap [flipNum (pathLast b rest),flipNum t])
 (ht:flipNum t≠flipNum (pathLast b rest)) :
 Derivable bs cap [flipNum a,flipNum t] := by
 have h:=implication_path a b rest hbase hpos
 have hp:pathLast b rest∈a::b::rest:=List.mem_cons.mpr (Or.inr (pathLast_mem b rest))
 exact implication_compose h hterminal (Ne.symm (hpos a (by simp) _ hp)) ht

-- The original G2020 forward clause schedule, including old duplicate
-- literals: one rule per distinct old signed literal, weaken to all
-- actual copies, then eliminate all copy literals against the propagated
-- terminal prefix-falsity implications.
theorem forward_clause_terminal (L:NumLaws) {bs cap old copies}
 (rules:List (Nat×Nat)) (z:Nat)
 (hsrc:Derivable bs cap old)
 (hcover:∀ i,i∈old↔i∈rules.map Prod.fst)
 (hnd:(rules.map Prod.fst).Nodup)
 (hdis:∀ r∈rules,r.2∉old ∧ r.2≠flipNum r.1)
 (hcopy:∀ r∈rules,Derivable bs cap [flipNum r.1,r.2])
 (hinc:∀ i∈rules.map Prod.snd,i∈copies)
 (hc:idxMask copies<2^cap)
 (hne:copies≠[]) (hcn:copies.Nodup)
 (hz:z∉copies) (hzd:∀ p∈copies,z≠flipNum p)
 (hterm:∀ p∈copies,Derivable bs cap [flipNum p,z]) :
 Derivable bs cap [z] := by
 have hstep:=substitute_from_empty hsrc hcover hnd hdis hcopy
 have hcopies:=derive_weak L hstep hinc hc
 let rs:=copies.map (fun p=>(p,z))
 have hproj:rs.map Prod.fst=copies:=by simp[rs,Function.comp_def]
 apply terminal_unit z hcopies hne (rules:=rs)
 · intro i;rw[hproj]
 · rw[hproj];exact hcn
 · exact hz
 · intro r hm
   obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
   exact ⟨rfl,hzd p hp⟩
 · intro r hm
   obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
   exact hterm p hp

-- Original G2020 backward clause schedule: recover all actual copies from
-- the chain, then replace each copy by its original literal through an
-- implication derived from cycle path + representative definition.
theorem backward_clause_original {bs cap} (l p:Nat) (rest:List (Nat×Nat))
 (rules:List (Nat×Nat)) (old:List Nat)
 (hstart:Derivable bs cap [l,p])
 (hbase:∀ c∈chainSuffix p rest,Derivable bs cap c)
 (hend:Derivable bs cap [flipNum (finalAux p rest)])
 (hfresh:∀ i∈p::rest.map Prod.snd,i∉[l]++litSeq rest ∧ flipNum i∉[l]++litSeq rest)
 (hdis:∀ i∈p::rest.map Prod.snd,∀ j∈p::rest.map Prod.snd,j≠flipNum i)
 (hcover:∀ i,i∈l::litSeq rest↔i∈rules.map Prod.fst)
 (hnd:(rules.map Prod.fst).Nodup)
 (hr:∀ r∈rules,r.2∉l::litSeq rest ∧ r.2≠flipNum r.1)
 (hproof:∀ r∈rules,Derivable bs cap [flipNum r.1,r.2])
 (he:∀ i,i∈rules.map Prod.snd↔i∈old) :
 Derivable bs cap old := by
 apply derive_reorder (substitute_from_empty (backward_chain_receipt l p rest hstart hbase hend hfresh hdis) hcover hnd hr hproof) he

theorem forest_from_derivable {bs cap} (ks:CNF)
 (h:∀ c∈ks,Derivable bs cap (c.map literalIndex)) : Nonempty (Forest bs cap ks) := by
 induction ks with
 | nil=>exact ⟨.nil⟩
 | cons c cs ih=>
   obtain ⟨t⟩:=h c (by simp)
   obtain ⟨ts⟩:=ih (fun d hd=>h d (by simp[hd]))
   exact ⟨.cons (idxMask_clause c ▸ t) ts⟩

theorem actual_packets_from_derivable (L:NumLaws) {bs cap} (ks:CNF)
 (hcap:∀ x∈bs,x<2^cap)
 (h:∀ c∈ks,Derivable bs cap (c.map literalIndex)) :
 ∃ (ops:List Instr) (js:List Nat) (rs:List Row),
  let w:=tapeWidth bs rs js ks
  js.length=ks.length ∧ compileOps bs cap [] ops=some rs ∧
  evalCode proofCode (a6 (carrier rs.length) w (packFields w.size bs)
       (carrier bs.length) (packFields w.size (rowFields rs)) cap)=1 ∧
  evalCode goalCode (a5 (carrier ks.length) w (packFields w.size (rowFields rs))
       (carrier rs.length) (packFields w.size (goalFields js ks)))=1 := by
 obtain ⟨fs⟩:=forest_from_derivable ks h
 obtain ⟨rs,hp⟩:=fs.actual_packets L hcap
 exact ⟨fs.code 0,fs.refs 0,rs,fs.refs_length 0,hp⟩


-- Accepted signed resolution is functional, even outside the scan width:
-- any nonzero operand bit outside the checked width contradicts actual
-- binary length. Useful for replaying a shared DAG without tree expansion.
theorem bit_zero_outside (L:NumLaws) (a y i:Nat) (h:a≤y) (hi:y.size≤i) :
 B a i=0 := by
 have hb:=B_bit a i
 by_cases he:B a i=1
 · have hh:=bit_within L h he
   omega
 · omega
theorem resolution_functional (L:NumLaws) (a b r p:Nat)
 (h:evalCode resCode (a4 a b r p)=1) :
 r=resolveMask a b p := by
 have hr:=((res_code_iff L ..).mp h).2.2
 apply Nat.eq_of_testBit_eq
 intro i
 have he:B r i=B (resolveMask a b p) i:=by
   rw [resolve_bits]
   by_cases hi:i<(a+b+r+1).size
   · exact hr i hi
   · have ha:=bit_zero_outside L a (a+b+r+1) i (by omega) (by omega)
     have hb:=bit_zero_outside L b (a+b+r+1) i (by omega) (by omega)
     have hc:=bit_zero_outside L r (a+b+r+1) i (by omega) (by omega)
     unfold resBit dropped
     rw [ha,hb,hc]
     split <;> split <;> decide
 rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
 exact congrArg (fun x=>decide (x=1)) he

#print axioms Tree.code_pos
#print axioms Tree.cap_bound
#print axioms compileOps_append
#print axioms compileOps_shape
#print axioms compileOps_length
#print axioms compileOps_preserve
#print axioms compile_premise_exact
#print axioms compile_res_exact
#print axioms compile_weak_exact
#print axioms Tree.emit
#print axioms Forest.refs_length
#print axioms Forest.emit
#print axioms Forest.actual_packets
#print axioms idxMask_member
#print axioms idxMask_ext
#print axioms idxMask_clause
#print axioms idxMask_erase
#print axioms idxMask_append
#print axioms idxMask_res
#print axioms idxMask_weak
#print axioms derive_base
#print axioms derive_reorder
#print axioms derive_res
#print axioms derive_weak
#print axioms flip_involutive
#print axioms flip_neq
#print axioms filter_append_end
#print axioms chain_step
#print axioms chain_end
#print axioms chain_fold
#print axioms finalAux_mem
#print axioms backward_chain_receipt
#print axioms implication_compose
#print axioms pathLast_mem
#print axioms implication_path
#print axioms substitute_all
#print axioms substitute_from_empty
#print axioms terminal_unit
#print axioms prefix_falsity_path
#print axioms forward_clause_terminal
#print axioms backward_clause_original
#print axioms forest_from_derivable
#print axioms actual_packets_from_derivable
#print axioms bit_zero_outside
#print axioms resolution_functional
end
end ATG.G2076
