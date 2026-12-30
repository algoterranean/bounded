import Global
namespace ATG.G2100
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.G2084 ATG.G2092 ATG.PaperII
noncomputable section
set_option maxHeartbeats 6000000
theorem markClause_get (c:List Literal) (j:Nat) (hj:j<(markClause c).length) :
 (markClause c)[j]=(decide (j=0),(c[j]'(by simpa[markClause_length] using hj)).positive) := by
 cases c with
 | nil=>simp[markClause] at hj
 | cons l ls=>
   cases j with
   | zero=>rfl
   | succ j=>simp[markClause]

theorem clauseFlags_get (start:Nat) (f:CNF) (s:Nat) (c:List Literal)
 (h:(s,c)∈clauseRoster start f) (j:Nat) (hj:j<c.length) :
 ∃ hi:s-start+j<(clauseFlags f).length,
 (clauseFlags f)[s-start+j]=(decide (j=0),c[j].positive) := by
 induction f generalizing start with
 | nil=>simp[clauseRoster] at h
 | cons a f ih=>
   simp only [clauseRoster,List.mem_cons,Prod.mk.injEq] at h
   rcases h with ⟨rfl,rfl⟩|h
   · refine ⟨by simp[flags_length];omega,?_⟩
     simp only [Nat.sub_self,Nat.zero_add,clauseFlags,List.map_cons,List.flatten_cons]
     rw [List.getElem_append_left (by simpa[markClause_length] using hj)]
     exact markClause_get _ _ _
   · obtain ⟨hi,he⟩:=ih (start+a.length) h
     have hb:=(clauseRoster_bound (start+a.length) f s c h).1
     have heq:s-start+j=a.length+(s-(start+a.length)+j):=by omega
     refine ⟨?_,?_⟩
     · rw [heq,flags_length,List.flatten_cons,List.length_append,←flags_length f]
       omega
     · simp only [clauseFlags,List.map_cons,List.flatten_cons]
       rw [List.getElem_append_right (by rw[markClause_length];omega : (markClause a).length≤s-start+j)]
       have hh:s-start+j-(markClause a).length=s-(start+a.length)+j:=by rw[markClause_length];omega
       simpa [hh,clauseFlags] using he

def auxGate (copy out:Nat) (first sign:Bool) : Gate :=
 if first then Gate.first out ⟨copy,sign⟩ else Gate.next out (out-1) ⟨copy,sign⟩

theorem auxPlan_get (copy start:Nat) (fs:List (Bool×Bool)) (i:Nat)
 (hi:i<(auxPlan copy start fs).length) :
 (auxPlan copy start fs)[i]=auxGate (copy+i) (start+i)
   (fs[i]'(by simpa[auxPlan_length] using hi)).1
   (fs[i]'(by simpa[auxPlan_length] using hi)).2 := by
 induction fs generalizing copy start i with
 | nil=>simp[auxPlan] at hi
 | cons z fs ih=>
   obtain ⟨b,c⟩:=z
   cases i with
   | zero=>rfl
   | succ i=>
     have h:i<(auxPlan (copy+1) (start+1) fs).length:=by simpa[auxPlan] using hi
     have hh:=ih (copy+1) (start+1) i h
     have hfs:i<fs.length:=by simpa[auxPlan_length] using h
     change (auxPlan (copy+1) (start+1) fs)[i]=auxGate (copy+(i+1)) (start+(i+1)) fs[i].1 fs[i].2
     simpa only [Nat.add_assoc,Nat.add_comm i 1] using hh

-- Actual forward gate at the global occurrence address of a real clause.
theorem actual_aux_gate (f:CNF) (s:Nat) (c:List Literal)
 (hs:(s,c)∈clauseRoster 0 f) (j:Nat) (hj:j<c.length) :
 auxGate (formulaWidth f+s+j) (formulaWidth f+f.flatten.length+s+j)
    (decide (j=0)) c[j].positive ∈ forwardPlan f := by
 let n:=formulaWidth f
 let L:=f.flatten.length
 obtain ⟨hi,he⟩:=clauseFlags_get 0 f s c hs j hj
 have hi':s+j<(clauseFlags f).length:=by simpa using hi
 have he':(clauseFlags f)[s+j]=(decide (j=0),c[j].positive):=by simpa using he
 have ha:s+j<(auxPlan n (n+L) (clauseFlags f)).length:=by rwa [auxPlan_length]
 have hg:=auxPlan_get n (n+L) (clauseFlags f) (s+j) ha
 rw [he'] at hg
 have hm: (auxPlan n (n+L) (clauseFlags f))[s+j]∈auxPlan n (n+L) (clauseFlags f):=List.getElem_mem ha
 change auxGate (n+s+j) (n+L+s+j) _ _∈_
 apply List.mem_append.mpr
 right
 simpa only [hg,Nat.add_assoc,n,L] using hm

-- Numeric signed-index clauses of the generated auxiliary definitions.
def firstDefs (l p:Nat) : List (List Nat) := [[flipNum p,flipNum l],[p,l]]
def nextDefs (prev l p:Nat) : List (List Nat) :=
 [[flipNum p,flipNum l],[flipNum p,prev],[p,flipNum prev,l]]
def suffixDefs (p:Nat) : List (Nat×Nat)→List (List Nat)
 | []=>[]
 | (l,q)::rest=>nextDefs p l q++suffixDefs q rest
def pairDefs : List (Nat×Nat)→List (List Nat)
 | []=>[]
 | (l,p)::rest=>firstDefs l p++suffixDefs p rest

theorem flip_literal (l:Literal) : flipNum (literalIndex l)=literalIndex (negLit l) := by
 unfold literalIndex negLit flipNum
 cases l.positive <;> simp <;> omega

theorem firstDefs_gate (copy out:Nat) (sign:Bool) :
 firstDefs (signedCopy 0 copy sign) (2*out+1)=
 (Gate.clauses (.first out ⟨copy,sign⟩)).map (fun c=>c.map literalIndex) := by
 unfold firstDefs Gate.clauses
 rw [flip_positive]
 have h: signedCopy 0 copy sign=literalIndex (⟨copy,sign⟩ : Literal):=by simp[signedCopy,literalIndex]
 rw[h,flip_literal]
 simp [literalIndex,neg,pos]

theorem nextDefs_gate (copy out prev:Nat) (sign:Bool) :
 nextDefs (2*prev+1) (signedCopy 0 copy sign) (2*out+1)=
 (Gate.clauses (.next out prev ⟨copy,sign⟩)).map (fun c=>c.map literalIndex) := by
 unfold nextDefs Gate.clauses
 rw [flip_positive,flip_positive]
 have h: signedCopy 0 copy sign=literalIndex (⟨copy,sign⟩ : Literal):=by simp[signedCopy,literalIndex]
 rw[h,flip_literal]
 simp [literalIndex,neg,pos]

-- Every actual pair definition is generated in the actual forward plan.
-- Proof by the exact local index in the pair list, no free auxiliary base.

theorem suffixDefs_membership (n L s:Nat) (c:List Literal) (hs:0<s) :
 ∀ d∈suffixDefs (auxPositive n L (s-1)) (indexedPairs n L s c),
 ∃ j,∃ hj:j<c.length,
 d∈(Gate.clauses (.next (n+L+s+j) (n+L+s+j-1) ⟨n+s+j,c[j].positive⟩)).map (fun c=>c.map literalIndex) := by
 induction c generalizing s with
 | nil=>simp[indexedPairs,suffixDefs]
 | cons l ls ih=>
   intro d hd
   simp only [indexedPairs,suffixDefs,List.mem_append] at hd
   rcases hd with hd|hd
   · refine ⟨0,by simp,?_⟩
     have he:nextDefs (auxPositive n L (s-1)) (signedCopy n s l.positive) (auxPositive n L s)=
       (Gate.clauses (.next (n+L+s) (n+L+s-1) ⟨n+s,l.positive⟩)).map (fun c=>c.map literalIndex) := by
       unfold auxPositive
       have h:n+L+(s-1)=n+L+s-1:=by omega
       rw [h]
       simpa [signedCopy] using nextDefs_gate (n+s) (n+L+s) (n+L+s-1) l.positive
     simpa [←he] using hd
   · have hd':d∈suffixDefs (auxPositive n L ((s+1)-1)) (indexedPairs n L (s+1) ls):=by simpa using hd
     obtain ⟨j,hj,he⟩:=ih (s+1) (by omega) d hd'
     refine ⟨j+1,by simpa using hj,?_⟩
     simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using he

theorem pairDefs_membership (n L s:Nat) (c:List Literal) :
 ∀ d∈pairDefs (indexedPairs n L s c),
 ∃ j,∃ hj:j<c.length,
 d∈(Gate.clauses (auxGate (n+s+j) (n+L+s+j) (decide (j=0)) c[j].positive)).map (fun c=>c.map literalIndex) := by
 cases c with
 | nil=>simp[indexedPairs,pairDefs]
 | cons l ls=>
   intro d hd
   simp only [indexedPairs,pairDefs,List.mem_append] at hd
   rcases hd with hd|hd
   · refine ⟨0,by simp,?_⟩
     have he:=firstDefs_gate (n+s) (n+L+s) l.positive
     simpa only [auxGate,decide_true,if_true,List.getElem_cons_zero,Nat.add_zero,←he,signedCopy,auxPositive,Nat.zero_add] using hd
   · have hd':d∈suffixDefs (auxPositive n L ((s+1)-1)) (indexedPairs n L (s+1) ls):=by simpa using hd
     obtain ⟨j,hj,he⟩:=suffixDefs_membership n L (s+1) ls (by omega) d hd'
     refine ⟨j+1,by simpa using hj,?_⟩
     simpa [auxGate,Nat.add_assoc,Nat.add_comm 1 j] using he

theorem forward_pairDefs_derivable (f:CNF) (cap:Nat)
 (hcap:∀ x∈forwardBases f,x<2^cap) (s:Nat) (c:List Literal)
 (hs:(s,c)∈clauseRoster 0 f) :
 ∀ d∈pairDefs (indexedPairs (formulaWidth f) f.flatten.length s c),Derivable (forwardBases f) cap d := by
 intro d hd
 obtain ⟨j,hj,hd⟩:=pairDefs_membership _ _ _ _ d hd
 obtain ⟨cc,hcc,rfl⟩:=List.mem_map.mp hd
 exact forward_def_derivable f cap hcap _ (actual_aux_gate f s c hs j hj) cc hcc

-- Structural chain nonterminal clauses really are positive-direction
-- gate definitions (no semantic implication premise needed).
theorem chainSuffix_derivable {bs cap} (p:Nat) (xs:List (Nat×Nat))
 (hdef:∀ d∈suffixDefs p xs,Derivable bs cap d) :
 ∀ d∈chainSuffix p xs,Derivable bs cap d := by
 induction xs generalizing p with
 | nil=>simp[chainSuffix]
 | cons z zs ih=>
   obtain ⟨l,q⟩:=z
   intro d hd
   rcases List.mem_cons.mp hd with rfl|hd
   · exact derive_reorder (hdef [q,flipNum p,l] (by simp[suffixDefs,nextDefs])) (by intro i;simp[or_left_comm,or_comm,or_assoc])
   · exact ih q (fun d hd=>hdef d (by simp[suffixDefs,hd])) d hd

-- Arbitrary-length prefix-falsity derivations. At every new auxiliary
-- the real definition implication transports every old copy literal's
-- negative implication, and the own-copy definition supplies the new one.
theorem prefix_falsity_fold {bs cap} (ls:List Nat) (p:Nat) (rest:List (Nat×Nat))
 (hprev:∀ l∈ls,Derivable bs cap [flipNum p,flipNum l])
 (hdefs:∀ d∈suffixDefs p rest,Derivable bs cap d)
 (hfresh:∀ a∈p::rest.map Prod.snd,a∉ls++litSeq rest)
 (hdis:∀ a∈p::rest.map Prod.snd,∀ b∈p::rest.map Prod.snd,b≠flipNum a) :
 ∀ l∈ls++litSeq rest,Derivable bs cap [flipNum (finalAux p rest),flipNum l] := by
 induction rest generalizing ls p with
 | nil=>simpa[litSeq,finalAux] using hprev
 | cons z rest ih=>
   obtain ⟨l,q⟩:=z
   have hs:Derivable bs cap [flipNum q,p]:=hdefs _ (by simp[suffixDefs,nextDefs])
   have ht:Derivable bs cap [flipNum q,flipNum l]:=hdefs _ (by simp[suffixDefs,nextDefs])
   have hprev' : ∀ i∈ls++[l],Derivable bs cap [flipNum q,flipNum i] := by
     intro i hi
     rcases List.mem_append.mp hi with hi|hi
     · have h1:p≠flipNum q:=hdis q (by simp) p (by simp)
       have h2:flipNum i≠flipNum p:=by
         intro he
         have he' := congrArg flipNum he
         rw [flip_involutive,flip_involutive] at he'
         exact (hfresh p (by simp)) (List.mem_append.mpr (Or.inl (by simpa[he'] using hi)))
       exact implication_compose hs (hprev i hi) (Ne.symm h1) h2
     · simp at hi
       subst i
       exact ht
   have hbase':∀ d∈suffixDefs q rest,Derivable bs cap d:=fun d hd=>hdefs d (by simp[suffixDefs,hd])
   have hf':∀ a∈q::rest.map Prod.snd,a∉(ls++[l])++litSeq rest:=by
     intro a ha
     have h:=hfresh a (by simp at ha ⊢;exact Or.inr ha)
     simpa [litSeq,List.append_assoc] using h
   have hd':∀ a∈q::rest.map Prod.snd,∀ b∈q::rest.map Prod.snd,b≠flipNum a:=by
     intro a ha b hb
     exact hdis a (by simp at ha ⊢;exact Or.inr ha) b (by simp at hb ⊢;exact Or.inr hb)
   simpa [litSeq,finalAux,List.append_assoc] using ih (ls++[l]) q hprev' hbase' hf' hd'

theorem singleton_terminal {bs cap} (copies:List Nat) (p:Nat)
 (hne:copies≠[]) (hnd:copies.Nodup)
 (hc:Derivable bs cap copies)
 (hf:p∉copies) (hff:flipNum p∉copies)
 (himp:∀ l∈copies,Derivable bs cap [flipNum p,flipNum l]) :
 Derivable bs cap [flipNum p] := by
 let rules:=copies.map (fun l=>(l,flipNum p))
 have hproj:rules.map Prod.fst=copies:=by simp[rules,Function.comp_def]
 apply terminal_unit (flipNum p) hc hne (rules:=rules)
 · intro i;rw[hproj]
 · rw[hproj];exact hnd
 · exact hff
 · intro r hr
   obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hr
   refine ⟨rfl,?_⟩
   intro he
   have hh:=congrArg flipNum he
   rw[flip_involutive,flip_involutive] at hh
   exact hf (hh ▸ hl)
 · intro r hr
   obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hr
   exact derive_reorder (himp l hl) (by intro i;simp[or_comm])


theorem global_forward_chain (A:NumLaws) (f:CNF) (cap:Nat)
 (hcap:∀ x∈forwardBases f,x<2^cap)
 (hbig:2*(formulaWidth f+2*f.flatten.length)≤cap)
 (s:Nat) (c:List Literal) (hc:c∈f) (hs:(s,c)∈clauseRoster 0 f) :
 ∀ d∈indexedChain (indexedPairs (formulaWidth f) f.flatten.length s c),
 Derivable (forwardBases f) cap d := by
 let n:=formulaWidth f
 let L:=f.flatten.length
 have hcopies:=global_forward_copies A f cap hcap hbig s c hc hs
 have hdefs:=forward_pairDefs_derivable f cap hcap s c hs
 have hL:s+c.length≤L:=by have hh:=(clauseRoster_bound 0 f s c hs).2;omega
 have hf:=indexedPairs_fresh n L s c hL
 have hd:=indexedPairs_aux_disjoint n L s c
 have hnd:=indexed_copy_nodup n L s c
 cases he:indexedPairs n L s c with
 | nil=>
   intro d h
   simp[indexedChain] at h
   subst d
   change Derivable (forwardBases f) cap ((indexedPairs n L s c).map Prod.fst) at hcopies
   rw [he] at hcopies
   exact hcopies
 | cons z zs=>
   obtain ⟨l,p⟩:=z
   rw[he] at hcopies hdefs hf hd hnd
   have hprev:∀ i∈[l],Derivable (forwardBases f) cap [flipNum p,flipNum i]:=by
     intro i hi
     simp at hi
     subst i
     exact hdefs _ (by simp[pairDefs,firstDefs])
   have hds:∀ d∈suffixDefs p zs,Derivable (forwardBases f) cap d:=fun d h=>hdefs d (by simp[pairDefs,h])
   have hf' : ∀ a∈p::zs.map Prod.snd,a∉[l]++litSeq zs := by
     intro a ha
     exact (hf a ha).1
   have hup:=prefix_falsity_fold [l] p zs hprev hds hf' hd
   have hmem:=finalAux_mem p zs
   have hfinal:=hf _ hmem
   have hterm:Derivable (forwardBases f) cap [flipNum (finalAux p zs)] := by
     exact singleton_terminal (l::litSeq zs) (finalAux p zs) (by simp)
       hnd hcopies hfinal.1 hfinal.2 hup
   intro d h
   rcases List.mem_cons.mp h with rfl|h
   · exact derive_reorder (hdefs [p,l] (by simp[pairDefs,firstDefs])) (by intro i;simp[or_comm])
   · rcases List.mem_append.mp h with h|h
     · exact chainSuffix_derivable p zs hds d h
     · simp at h
       subst d
       exact hterm

theorem forward_cycle_input (f:CNF) (cap:Nat)
 (hcap:∀ x∈forwardBases f,x<2^cap) (i:Nat) (hi:i<f.flatten.length) :
 Derivable (forwardBases f) cap (targetEdge f i) := by
 let n:=formulaWidth f
 let v:=(f.flatten.getD i ⟨0,false⟩).zeroBasedName
 obtain ⟨j,hj⟩:=actual_next_exists f.flatten v i hi rfl
 have hmember:=nextOccurrence_mem _ _ _ hj
 obtain ⟨hj',hname⟩:=(occurrence_member ..).mp hmember
 have hni:f.flatten[i].zeroBasedName=v:=by
   unfold v
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
   rfl
 have hnj:f.flatten[j].zeroBasedName=v:=by
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] at hname
   exact hname
 have hgi:Gate.copy (n+i) v∈forwardPlan f:=by
   rw[←hni]
   exact List.mem_append.mpr (Or.inl (copyPlan_mem_at n n f.flatten i hi))
 have hgj:Gate.copy (n+j) v∈forwardPlan f:=by
   rw[←hnj]
   exact List.mem_append.mpr (Or.inl (copyPlan_mem_at n n f.flatten j hj'))
 have h1:Derivable (forwardBases f) cap [flipNum (copyPositive n i),2*v+1]:=by
   rw[copyPositive_flip]
   exact forward_def_derivable f cap hcap _ hgi [neg (n+i),pos v] (by simp[Gate.clauses])
 have h2:Derivable (forwardBases f) cap [flipNum (2*v+1),copyPositive n j]:=by
   rw[flip_positive]
   exact derive_reorder (forward_def_derivable f cap hcap _ hgj [pos (n+j),neg v] (by simp[Gate.clauses])) (by intro p;simp[literalIndex,pos,neg,or_comm,copyPositive])
 have hres:=implication_compose h1 h2 (by rw[copyPositive_flip];omega) (by rw[flip_positive];unfold copyPositive;omega)
 have htarget:targetEdge f i=signedEdge n (i,j):=by
   unfold targetEdge
   change signedEdge n (i,(nextOccurrence (occurrenceGroup f.flatten v) i).getD i)=_
   rw[hj];rfl
 rw[htarget]
 exact hres

theorem clauseRoster_mem (start:Nat) (f:CNF) (s:Nat) (c:List Literal)
 (h:(s,c)∈clauseRoster start f) : c∈f := by
 induction f generalizing start with
 | nil=>simp[clauseRoster] at h
 | cons a f ih=>
   simp only [clauseRoster,List.mem_cons,Prod.mk.injEq] at h
   rcases h with ⟨_,rfl⟩|h
   · simp
   · exact List.mem_cons.mpr (Or.inr (ih _ h))

theorem forward_all (A:NumLaws) (f:CNF) (cap:Nat)
 (hcap:∀ x∈forwardBases f,x<2^cap)
 (hbig:2*(formulaWidth f+2*f.flatten.length)≤cap)
 (d:List Nat) (hd:d∈targetIndices f) :
 Derivable (forwardBases f) cap d := by
 rcases List.mem_append.mp hd with hc|he
 · obtain ⟨cs,hs,hd⟩:=List.mem_flatten.mp hc
   obtain ⟨⟨s,c⟩,hr,rfl⟩:=List.mem_map.mp hs
   exact global_forward_chain A f cap hcap hbig s c (clauseRoster_mem 0 f s c hr) hr d hd
 · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp he
   exact forward_cycle_input f cap hcap i (List.mem_range.mp hi)


theorem source_literal_support (f:CNF) :
 ∀ l∈f.flatten,l.zeroBasedName<formulaWidth f := by
 intro l hl
 obtain ⟨c,hc,hl⟩:=List.mem_flatten.mp hl
 exact literal_lt_width hc hl

theorem forwardPlan_bounds (f:CNF) :
 ∀ g∈forwardPlan f,g.output<formulaWidth f+2*f.flatten.length ∧
   ∀ i∈g.inputs,i<formulaWidth f+2*f.flatten.length := by
 let n:=formulaWidth f
 let L:=f.flatten.length
 intro g hg
 rcases List.mem_append.mp hg with hg|hg
 · obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hg
   have h:=copyPlan_order n n f.flatten (Nat.le_refl _) (source_literal_support f) j hj
   have hj':j<L:=by simpa[copyPlan_length,L] using hj
   refine ⟨by rw[h.1];omega,?_⟩
   intro i hi
   have hb:=h.2 i hi
   omega
 · obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hg
   have hj':j<L:=by simpa[auxPlan_length,flags_length,L] using hj
   have h:=auxPlan_order n (n+L) (clauseFlags f) (by omega) j hj
   refine ⟨by rw[h.1];omega,?_⟩
   intro i hi
   have hb:=h.2 i hi
   omega

theorem forward_base_cap (f:CNF) :
 ∀ m∈forwardBases f,m<2^(2*(formulaWidth f+2*f.flatten.length)) := by
 intro m hm
 rcases List.mem_append.mp hm with hm|hm
 · obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hm
   rw [←idxMask_clause]
   apply idxMask_cap
   intro p hp
   obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hp
   have hn:=literal_lt_width hc hl
   unfold literalIndex
   split<;>omega
 · obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hm
   obtain ⟨g,hg,hc⟩:=defs_member_gate _ c hc
   have hb:=forwardPlan_bounds f g hg
   rw [←idxMask_clause]
   apply idxMask_cap
   intro p hp
   obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hp
   have hs:=gate_clauses_support g c l hc hl
   have hn:l.zeroBasedName<formulaWidth f+2*f.flatten.length:=by
     rcases hs with h|h
     · rw[h];exact hb.1
     · exact hb.2 _ h
   unfold literalIndex
   split<;>omega

theorem forward_base_raw_exact (f:CNF) :
 forwardBases f=rawMasks (f++defs (forwardPlan f)) := by
 simp[forwardBases,rawMasks]

theorem forward_packets_unconditional (A:NumLaws) (f:CNF) :
 ∃ (ops:List Instr) (js:List Nat) (rs:List Row),
  let bs:=rawMasks (f++defs (forwardPlan f))
  let ks:=shiftCNF (formulaWidth f) (structuralTarget f)
  let w:=tapeWidth bs rs js ks
  js.length=ks.length ∧ compileOps bs (2*(formulaWidth f+2*f.flatten.length)) [] ops=some rs ∧
  evalCode proofCode (a6 (carrier rs.length) w (packFields w.size bs)
       (carrier bs.length) (packFields w.size (rowFields rs)) (2*(formulaWidth f+2*f.flatten.length)))=1 ∧
  evalCode goalCode (a5 (carrier ks.length) w (packFields w.size (rowFields rs))
       (carrier rs.length) (packFields w.size (goalFields js ks)))=1 := by
 rw [←forward_base_raw_exact f]
 apply actual_packets_from_derivable A _ (forward_base_cap f)
 intro c hc
 apply forward_all A f _ (forward_base_cap f) (Nat.le_refl _)
 rw [←structural_shift_indices f]
 exact List.mem_map.mpr ⟨c,hc,rfl⟩

theorem forward_base_literals (f:CNF) :
 ∀ c∈(f++defs (forwardPlan f)),∀ l∈c,l.zeroBasedName<formulaWidth f+2*f.flatten.length := by
 intro c hc l hl
 have hm:clauseMask c∈forwardBases f:=by rw[forward_base_raw_exact];exact List.mem_map.mpr ⟨c,hc,rfl⟩
 exact cap_literal c l hl _ (forward_base_cap f _ hm)

theorem target_literals (f:CNF) :
 ∀ c∈shiftCNF (formulaWidth f) (structuralTarget f),
 ∀ l∈c,l.zeroBasedName<formulaWidth f+2*f.flatten.length := by
 intro c hc l hl
 have hd:c.map literalIndex∈targetIndices f:=by
   rw[←structural_shift_indices f];exact List.mem_map.mpr ⟨c,hc,rfl⟩
 have hp:literalIndex l∈c.map literalIndex:=List.mem_map.mpr ⟨l,hl,rfl⟩
 have hh:=(target_within f _ hd _ hp).2
 unfold literalIndex at hh
 split at hh<;>omega

theorem shift_zero (f:CNF) : shiftCNF 0 f=f := by
 unfold shiftCNF
 have hmap:∀ c:List Literal,c.map (shiftLit 0)=c:=by
   intro c
   calc
     c.map (shiftLit 0)=c.map id:=List.map_inj_left.mpr (fun l _=>by cases l;simp[shiftLit])
     _=c:=List.map_id _
 calc f.map (fun c=>List.map (shiftLit 0) c)=f.map id:=List.map_inj_left.mpr (fun c _=>hmap c)
      _=f:=List.map_id _

theorem raw_forward_witness (A:NumLaws) (F K W:Word) (f:CNF) (a:Word)
 (hf:RawParser.parse F=some f) (hk:RawParser.parse K=some (structuralTarget f))
 (ha:RawParser.stripMarker W=some a) (hv:RawParser.verify F W=true) :
 RawParser.verify K
  (bitWord (formulaWidth (structuralTarget f))
      (fun i=>extend (forwardPlan f) (loadAssignment 0 a) (formulaWidth f+i))
      ++[true])=true := by
 let n:=formulaWidth f
 let L:=f.flatten.length
 let ks:=shiftCNF n (structuralTarget f)
 let bs:=f++defs (forwardPlan f)
 let b:=rawMasks bs
 obtain ⟨ops,js,rs,h⟩:=forward_packets_unconditional A f
 have h' : js.length=ks.length ∧ compileOps b (2*(n+2*L)) [] ops=some rs ∧
    evalCode proofCode (a6 (carrier rs.length) (tapeWidth b rs js ks)
       (packFields (tapeWidth b rs js ks).size b) (carrier b.length)
       (packFields (tapeWidth b rs js ks).size (rowFields rs)) (2*(n+2*L)))=1 ∧
    evalCode goalCode (a5 (carrier ks.length) (tapeWidth b rs js ks)
       (packFields (tapeWidth b rs js ks).size (rowFields rs)) (carrier rs.length)
       (packFields (tapeWidth b rs js ks).size (goalFields js ks)))=1 := h
 let w:=tapeWidth b rs js ks
 have hbd:∀ x∈b,x<2^w.size:=fun x hx=>paid_fields A _ _ (by simp[hx])
 have hgd:∀ x∈goalFields js ks,x<2^w.size:=fun x hx=>paid_fields A _ _ (by simp[hx])
 apply raw_receipt_transport A F K W f (structuralTarget f) a 0 n (List.range n)
    (forwardPlan f) js w (carrier b.length) (carrier rs.length) (carrier ks.length)
    (packFields w.size (rowFields rs)) (n+2*L) (2*(n+2*L))
    hf hk ha hv (forwardPlan_legal f)
 · rw[shift_zero]
   intro c hc l hl
   exact List.mem_range.mpr (literal_lt_width hc hl)
 · rw[carrier_size A,shift_zero];simp[b,bs,rawMasks]
 · rw[carrier_size A]
 · exact h'.1
 · rw[shift_zero];exact hbd
 · exact hgd
 · rw[shift_zero];exact forward_base_literals f
 · exact target_literals f
 · rw[shift_zero];exact h'.2.2.1
 · exact h'.2.2.2


def structuralNormalizeRaw (F:Word) : Option Word :=
 (RawParser.parse F).map (fun f=>encodeCNF (structuralTarget f))

theorem structuralNormalizeRaw_exact (F K:Word) :
 structuralNormalizeRaw F=some K ↔ ∃ f,RawParser.parse F=some f ∧ K=encodeCNF (structuralTarget f) := by
 unfold structuralNormalizeRaw
 cases he:RawParser.parse F with
 | none=>simp
 | some f=>simp[eq_comm]

theorem structuralNormalizeRaw_parse (F K:Word) (h:structuralNormalizeRaw F=some K) :
 ∃ f,RawParser.parse F=some f ∧ RawParser.parse K=some (structuralTarget f) := by
 obtain ⟨f,hf,rfl⟩:=structuralNormalizeRaw_exact F K |>.mp h
 exact ⟨f,hf,RawParser.parse_complete _⟩

-- Direct exact raw standard SAT equivalence without a free proof/goal
-- array or a semantic witness-extension assumption.
theorem structural_raw_sat_iff (A:NumLaws) (F K:Word) (h:structuralNormalizeRaw F=some K) :
 (∃ W,RawParser.verify F W=true) ↔ ∃ Z,RawParser.verify K Z=true := by
 obtain ⟨f,hf,hk⟩:=structuralNormalizeRaw_parse F K h
 constructor
 · rintro ⟨W,hw⟩
   cases ha:RawParser.stripMarker W with
   | none=>simp [RawParser.verify,hf,ha] at hw
   | some a=>
     exact ⟨_,raw_forward_witness A F K W f a hf hk ha hw⟩
 · rintro ⟨Z,hz⟩
   cases ha:RawParser.stripMarker Z with
   | none=>simp [RawParser.verify,hk,ha] at hz
   | some a=>
     exact ⟨_,raw_backward_witness A F K Z f a hf hk ha hz⟩

-- Exact same legal marked raw relation as the conventional G2012
-- challenge transport: a rejected transported genuine challenge forces
-- original challenge rejection. No semantic assertion about arbitrary
-- invalid or missing target terminal history is introduced.
theorem structural_no_challenge (A:NumLaws) (F K W:Word) (f:CNF) (a:Word)
 (hf:RawParser.parse F=some f) (hk:RawParser.parse K=some (structuralTarget f))
 (ha:RawParser.stripMarker W=some a)
 (hno:RawParser.verify K
   (bitWord (formulaWidth (structuralTarget f))
      (fun i=>extend (forwardPlan f) (loadAssignment 0 a) (formulaWidth f+i))++[true])=false) :
 RawParser.verify F W=false := by
 cases hv:RawParser.verify F W
 · rfl
 · have hh:=raw_forward_witness A F K W f a hf hk ha hv
   rw[hno] at hh
   contradiction


-- High-level streaming invariant of the two ordered source passes.
-- These are actual finite structural state/cursor equations, not yet
-- a theorem about D2010's 255-state physical transition table.
def chainStream (n L start:Nat) : CNF→List (List Nat)
 | []=>[]
 | c::cs=>indexedChain (indexedPairs n L start c)++chainStream n L (start+c.length) cs
theorem chainStream_roster (n L start:Nat) (f:CNF) :
 chainStream n L start f=
 ((clauseRoster start f).map (fun sc=>indexedChain (indexedPairs n L sc.1 sc.2))).flatten := by
 induction f generalizing start with
 | nil=>rfl
 | cons c cs ih=>simp only [chainStream,clauseRoster,List.map_cons,List.flatten_cons,ih]
theorem chainStream_append (n L start:Nat) (pre post:CNF) :
 chainStream n L start (pre++post)=
 chainStream n L start pre++chainStream n L (start+pre.flatten.length) post := by
 induction pre generalizing start with
 | nil=>simp[chainStream]
 | cons c cs ih=>
   simp only [List.cons_append,chainStream,ih,List.flatten_cons,List.length_append,List.append_assoc,Nat.add_assoc]
theorem chain_cursor_invariant (f pre post:CNF) (hf:f=pre++post) :
 targetChains f=
 chainStream (formulaWidth f) f.flatten.length 0 pre++
 chainStream (formulaWidth f) f.flatten.length pre.flatten.length post := by
 unfold targetChains
 rw [←chainStream_roster]
 have he:=chainStream_append (formulaWidth f) f.flatten.length 0 pre post
 rw [←hf] at he
 simpa using he

def edgeStream (f:CNF) (i:Nat) : Nat→List (List Nat)
 | 0=>[]
 | k+1=>targetEdge f i::edgeStream f (i+1) k
theorem edgeStream_range (f:CNF) (i k:Nat) :
 edgeStream f i k=(List.range k).map (fun j=>targetEdge f (i+j)) := by
 induction k generalizing i with
 | zero=>rfl
 | succ k ih=>
   -- range_succ_eq_map: prepend 0 then shift remaining addresses.
   rw [List.range_succ_eq_map]
   simp only [edgeStream,List.map_cons,List.map_map,Function.comp_apply,Nat.add_zero,ih,Nat.add_assoc,Nat.add_comm 1]
   rfl
theorem edgeStream_append (f:CNF) (i a b:Nat) :
 edgeStream f i (a+b)=edgeStream f i a++edgeStream f (i+a) b := by
 induction a generalizing i with
 | zero=>simp[edgeStream]
 | succ a ih=>
   rw [Nat.succ_add]
   simp only [edgeStream,ih,List.cons_append,Nat.add_assoc,Nat.add_comm 1 a]
theorem edge_cursor_invariant (f:CNF) (i:Nat) (hi:i≤f.flatten.length) :
 targetEdges f=edgeStream f 0 i++edgeStream f i (f.flatten.length-i) := by
 unfold targetEdges
 rw [←show edgeStream f 0 f.flatten.length=(List.range f.flatten.length).map (targetEdge f) by simpa using edgeStream_range f 0 f.flatten.length]
 have he:=edgeStream_append f 0 i (f.flatten.length-i)
 rw [show i+(f.flatten.length-i)=f.flatten.length by omega] at he
 simpa using he

theorem structural_passes_exact (f:CNF) :
 targetIndices f=
 chainStream (formulaWidth f) f.flatten.length 0 f++edgeStream f 0 f.flatten.length := by
 unfold targetIndices targetChains targetEdges
 rw [chainStream_roster]
 rw [edgeStream_range]
 simp

#print axioms markClause_get
#print axioms clauseFlags_get
#print axioms auxPlan_get
#print axioms actual_aux_gate
#print axioms flip_literal
#print axioms firstDefs_gate
#print axioms nextDefs_gate
#print axioms suffixDefs_membership
#print axioms pairDefs_membership
#print axioms forward_pairDefs_derivable
#print axioms chainSuffix_derivable
#print axioms prefix_falsity_fold
#print axioms singleton_terminal
#print axioms global_forward_chain
#print axioms forward_cycle_input
#print axioms clauseRoster_mem
#print axioms forward_all
#print axioms source_literal_support
#print axioms forwardPlan_bounds
#print axioms forward_base_cap
#print axioms forward_base_raw_exact
#print axioms forward_packets_unconditional
#print axioms forward_base_literals
#print axioms target_literals
#print axioms shift_zero
#print axioms raw_forward_witness
#print axioms structuralNormalizeRaw_exact
#print axioms structuralNormalizeRaw_parse
#print axioms structural_raw_sat_iff
#print axioms structural_no_challenge
#print axioms chainStream_roster
#print axioms chainStream_append
#print axioms chain_cursor_invariant
#print axioms edgeStream_range
#print axioms edgeStream_append
#print axioms edge_cursor_invariant
#print axioms structural_passes_exact
end
end ATG.G2100
