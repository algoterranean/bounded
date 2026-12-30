import ClauseIndex
namespace ATG.G2092
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.G2084 ATG.PaperII
noncomputable section
set_option maxHeartbeats 6000000

-- Exact structural D2010 output in the combined source/target signed
-- namespace. The original emitter emits these chains in source order
-- followed by one successor edge per occurrence in global order.
def targetChains (f:CNF) : List (List Nat) :=
 ((clauseRoster 0 f).map (fun sc=>indexedChain (indexedPairs (formulaWidth f) f.flatten.length sc.1 sc.2))).flatten
def targetEdge (f:CNF) (i:Nat) : List Nat :=
 let v := (f.flatten.getD i ⟨0,false⟩).zeroBasedName
 let j := (nextOccurrence (occurrenceGroup f.flatten v) i).getD i
 signedEdge (formulaWidth f) (i,j)
def targetEdges (f:CNF) : List (List Nat) := (List.range f.flatten.length).map (targetEdge f)
def targetIndices (f:CNF) := targetChains f++targetEdges f
def backBases (f:CNF) : List Nat :=
 (targetIndices f).map idxMask++(defs (backwardPlan f)).map clauseMask

theorem target_chain_mem (f:CNF) (s:Nat) (c:List Literal)
 (hc:(s,c)∈clauseRoster 0 f) (d:List Nat)
 (hd:d∈indexedChain (indexedPairs (formulaWidth f) f.flatten.length s c)) :
 d∈targetIndices f := by
 apply List.mem_append.mpr
 left
 exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨(s,c),hc,rfl⟩,hd⟩

theorem target_edge_mem (f:CNF) (v i j:Nat) (hi:i<f.flatten.length)
 (hv:(f.flatten.getD i ⟨0,false⟩).zeroBasedName=v)
 (hj:nextOccurrence (occurrenceGroup f.flatten v) i=some j) :
 signedEdge (formulaWidth f) (i,j)∈targetIndices f := by
 apply List.mem_append.mpr
 right
 apply List.mem_map.mpr
 refine ⟨i,List.mem_range.mpr hi,?_⟩
 unfold targetEdge
 rw[hv]
 dsimp only
 rw[hj]
 rfl

theorem back_input_derivable (f:CNF) (cap:Nat)
 (hcap:∀ x∈backBases f,x<2^cap) (d:List Nat) (hd:d∈targetIndices f) :
 Derivable (backBases f) cap d := by
 have hm:idxMask d∈backBases f:=List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨d,hd,rfl⟩))
 exact derive_base _ _ _ hm (hcap _ hm)

theorem defs_contains (gs:List Gate) (g:Gate) (hg:g∈gs) (c:List Literal) (hc:c∈g.clauses) :
 c∈defs gs := by
 induction gs with
 | nil=>simp at hg
 | cons x xs ih=>
   rcases List.mem_cons.mp hg with rfl|hh
   · exact List.mem_append.mpr (Or.inl hc)
   · exact List.mem_append.mpr (Or.inr (ih hh))

theorem back_def_derivable (f:CNF) (cap:Nat)
 (hcap:∀ x∈backBases f,x<2^cap) (g:Gate) (hg:g∈backwardPlan f) (c:List Literal) (hc:c∈g.clauses) :
 Derivable (backBases f) cap (c.map literalIndex) := by
 have hm:clauseMask c∈backBases f:=List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c,defs_contains _ _ hg _ hc,rfl⟩))
 rw [←idxMask_clause] at hm
 exact derive_base _ _ _ hm (hcap _ hm)

theorem backPlan_copy_mem (n:Nat) (ls:List Literal) (s cnt v r:Nat)
 (hsv:s≤v) (hvn:v<s+cnt) (hr:firstIndex v ls=some r) :
 Gate.copy v (n+r)∈backPlan n ls s cnt := by
 induction cnt generalizing s with
 | zero=>omega
 | succ cnt ih=>
   by_cases he:s=v
   · subst s
     simp [backPlan,hr]
   · apply List.mem_cons.mpr
     right
     exact ih (s+1) (by omega) (by omega)

theorem global_backward_copy_rules (f:CNF) (cap:Nat)
 (hcap:∀ x∈backBases f,x<2^cap) (i:Nat) (hi:i<f.flatten.length) :
 let l:=f.flatten[i]
 Derivable (backBases f) cap [flipNum (signedCopy (formulaWidth f) i l.positive),literalIndex l] := by
 dsimp only
 let l:=f.flatten[i]
 let v:=l.zeroBasedName
 let n:=formulaWidth f
 have hv:v<n:=by
   obtain ⟨c,hc,hl⟩:=List.mem_flatten.mp (List.getElem_mem hi)
   exact literal_lt_width hc hl
 have hname:(f.flatten.getD i ⟨0,false⟩).zeroBasedName=v:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
   rfl
 cases hr:firstIndex v f.flatten with
 | none=>
   have hn:=(firstIndex_none v f.flatten).mp hr l (List.getElem_mem hi)
   exact False.elim (hn rfl)
 | some r=>
   have hgate:Gate.copy v (n+r)∈backwardPlan f:=
     backPlan_copy_mem n f.flatten 0 n v r (by omega) (by omega) hr
   have hxr:Derivable (backBases f) cap [flipNum (2*v+1),copyPositive n r] := by
     have h:=back_def_derivable f cap hcap _ hgate [neg v,pos (n+r)] (by simp[Gate.clauses])
     rw [flip_positive]
     exact h
   have hrx:Derivable (backBases f) cap [flipNum (copyPositive n r),2*v+1] := by
     have h:=back_def_derivable f cap hcap _ hgate [pos v,neg (n+r)] (by simp[Gate.clauses])
     rw [copyPositive_flip]
     exact derive_reorder h (by intro i;simp[literalIndex,pos,neg,or_comm])
   have hp:=actual_representative_from_edges n f.flatten v i r hi hname hr
     (fun a b ha hv hn=>back_input_derivable f cap hcap _ (target_edge_mem f v a b ha hv hn)) hrx hxr
   cases hs:l.positive
   · change Derivable (backBases f) cap [flipNum (signedCopy n i false),literalIndex l]
     have hh: flipNum (signedCopy n i false)=copyPositive n i:=by simp[signedCopy,copyPositive,flipNum]
     have he:literalIndex l=flipNum (2*v+1):=by rw[flip_positive];simp[literalIndex,v,hs]
     rw[hh,he];exact hp.2
   · change Derivable (backBases f) cap [flipNum (signedCopy n i true),literalIndex l]
     have hh:signedCopy n i true=copyPositive n i:=by simp[signedCopy,copyPositive]
     have he:literalIndex l=2*v+1:=by simp[literalIndex,v,hs]
     rw[hh,he];exact hp.1

def backRules (n start:Nat) : List Literal→List (Nat×Nat)
 | []=>[]
 | l::ls=>(signedCopy n start l.positive,literalIndex l)::backRules n (start+1) ls

theorem backRules_fst (n L start:Nat) (c:List Literal) :
 (backRules n start c).map Prod.fst=(indexedPairs n L start c).map Prod.fst := by
 induction c generalizing start with
 | nil=>rfl
 | cons l ls ih=>simp[backRules,indexedPairs,ih]

theorem backRules_snd (n start:Nat) (c:List Literal) :
 (backRules n start c).map Prod.snd=c.map literalIndex := by
 induction c generalizing start with
 | nil=>rfl
 | cons l ls ih=>simp[backRules,ih]

theorem backRules_member (n start:Nat) (c:List Literal) (r:Nat×Nat) (hr:r∈backRules n start c) :
 ∃ j, ∃ hj:j<c.length,r=(signedCopy n (start+j) c[j].positive,literalIndex c[j]) := by
 induction c generalizing start with
 | nil=>simp[backRules] at hr
 | cons l ls ih=>
   rcases List.mem_cons.mp hr with rfl|hh
   · exact ⟨0,by simp,rfl⟩
   · obtain ⟨j,hj,he⟩:=ih (start+1) hh
     refine ⟨j+1,by simpa using hj,?_⟩
     simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using he

theorem clauseRoster_covers (start:Nat) (f:CNF) (c:List Literal) (h:c∈f) :
 ∃ s,(s,c)∈clauseRoster start f := by
 induction f generalizing start with
 | nil=>simp at h
 | cons a f ih=>
   rcases List.mem_cons.mp h with rfl|h
   · exact ⟨start,by simp[clauseRoster]⟩
   · obtain ⟨s,hs⟩:=ih (start+a.length) h
     exact ⟨s,by simp[clauseRoster,hs]⟩

-- Actual arbitrary source clause recovery from the whole structural
-- target + checked backward gate definitions. No external local receipt
-- premises remain: every local pivot implication is generated above.
theorem backward_all (f:CNF) (cap:Nat)
 (hcap:∀ x∈backBases f,x<2^cap) (c:List Literal) (hc:c∈f) :
 Derivable (backBases f) cap (c.map literalIndex) := by
 let n:=formulaWidth f
 let L:=f.flatten.length
 obtain ⟨s,hs⟩:=clauseRoster_covers 0 f c hc
 let copies:=(indexedPairs n L s c).map Prod.fst
 let rules:=backRules n s c
 have hf:rules.map Prod.fst=copies:=backRules_fst n L s c
 have hsnd:rules.map Prod.snd=c.map literalIndex:=backRules_snd n s c
 have hcopies:Derivable (backBases f) cap copies:=
    global_backward_chain n f s c hs (fun d hd=>back_input_derivable f cap hcap d (target_chain_mem f s c hs d hd))
 have hnd:(rules.map Prod.fst).Nodup:=by rw[hf];exact indexed_copy_nodup n L s c
 have hdis:∀ r∈rules,r.2∉copies ∧ r.2≠flipNum r.1:=by
   intro r hr
   obtain ⟨j,hj,rfl⟩:=backRules_member n s c r hr
   have hm:c[j]∈c:=List.getElem_mem hj
   have hn:c[j].zeroBasedName<n:=literal_lt_width hc hm
   have hlow:literalIndex c[j]<2*n:=by unfold literalIndex;split<;>omega
   constructor
   · intro hm
     obtain ⟨u,hu,he⟩:=List.mem_map.mp hm
     obtain ⟨i,b,hi,hj,rfl⟩:=indexedPairs_member n L s c u hu
     change signedCopy n i b=literalIndex c[j] at he
     unfold signedCopy at he
     split at he <;> omega
   · unfold signedCopy flipNum
     split <;> omega
 have hproof:∀ r∈rules,Derivable (backBases f) cap [flipNum r.1,r.2]:=by
   intro r hr
   obtain ⟨j,hj,rfl⟩:=backRules_member n s c r hr
   obtain ⟨hi,he⟩:=clauseRoster_get 0 f s c hs j hj
   have hi':s+j<f.flatten.length:=by simpa using hi
   have he':f.flatten[s+j]=c[j]:=by simpa using he
   simpa only [he'] using global_backward_copy_rules f cap hcap (s+j) hi'
 have hout:=substitute_from_empty hcopies (fun i=>by rw[hf]) hnd hdis hproof
 simpa only [hsnd] using hout

theorem backward_packets (A:NumLaws) (f:CNF) (cap:Nat)
 (hcap:∀ x∈backBases f,x<2^cap) :
 ∃ (ops:List Instr) (js:List Nat) (rs:List Row),
  let w:=tapeWidth (backBases f) rs js f
  js.length=f.length ∧ compileOps (backBases f) cap [] ops=some rs ∧
  evalCode proofCode (a6 (carrier rs.length) w (packFields w.size (backBases f))
       (carrier (backBases f).length) (packFields w.size (rowFields rs)) cap)=1 ∧
  evalCode goalCode (a5 (carrier f.length) w (packFields w.size (rowFields rs))
       (carrier rs.length) (packFields w.size (goalFields js f)))=1 :=
 actual_packets_from_derivable A f hcap (backward_all f cap hcap)


def Within (lo hi p:Nat) : Prop := 2*lo≤p ∧ p<2*hi
theorem flip_within {lo hi p} (h:Within lo hi p) : Within lo hi (flipNum p) := by
 unfold Within flipNum at *
 omega

theorem indexed_pairs_within (n L s:Nat) (c:List Literal) (h:s+c.length≤L) :
 ∀ z∈indexedPairs n L s c,Within n (n+2*L) z.1 ∧ Within n (n+2*L) z.2 := by
 intro z hz
 obtain ⟨i,b,hi,hj,rfl⟩:=indexedPairs_member n L s c z hz
 unfold Within signedCopy auxPositive
 cases b <;> simp <;> omega

theorem chainSuffix_within {lo hi} (p:Nat) (xs:List (Nat×Nat))
 (hp:Within lo hi p) (hx:∀ z∈xs,Within lo hi z.1 ∧ Within lo hi z.2) :
 ∀ d∈chainSuffix p xs,∀ i∈d,Within lo hi i := by
 induction xs generalizing p with
 | nil=>simp[chainSuffix]
 | cons z xs ih=>
   obtain ⟨l,q⟩:=z
   intro d hd i hm
   have hq:=hx (l,q) (by simp)
   rcases List.mem_cons.mp hd with rfl|hd
   · simp at hm
     rcases hm with rfl|rfl|rfl
     · exact flip_within hp
     · exact hq.1
     · exact hq.2
   · exact ih q hq.2 (fun z hz=>hx z (by simp[hz])) d hd i hm

theorem indexedChain_within {lo hi} (xs:List (Nat×Nat))
 (hx:∀ z∈xs,Within lo hi z.1 ∧ Within lo hi z.2) :
 ∀ d∈indexedChain xs,∀ i∈d,Within lo hi i := by
 cases xs with
 | nil=>simp[indexedChain]
 | cons z xs=>
   obtain ⟨l,p⟩:=z
   have hp:=hx (l,p) (by simp)
   intro d hd i hm
   rcases List.mem_cons.mp hd with rfl|hd
   · simp at hm
     rcases hm with rfl|rfl
     · exact hp.1
     · exact hp.2
   · rcases List.mem_append.mp hd with hs|hf
     · exact chainSuffix_within p xs hp.2 (fun z hz=>hx z (by simp[hz])) d hs i hm
     · simp at hf
       subst d
       simp at hm
       subst i
       apply flip_within
       have hg:=finalAux_mem p xs
       rcases List.mem_cons.mp hg with h0|hg
       · rw[h0];exact hp.2
       · obtain ⟨z,hz,he⟩:=List.mem_map.mp hg
         rw[←he]
         exact (hx z (by simp[hz])).2

theorem nextOccurrence_mem (xs:List Nat) (i j:Nat) (h:nextOccurrence xs i=some j) : j∈xs := by
 unfold nextOccurrence at h
 cases he:xs.find? (fun x=>i<x) with
 | none=>
   have hh:xs.head?=some j:=by simpa[he] using h
   obtain ⟨ys,rfl⟩:=List.head?_eq_some_iff.mp hh
   simp
 | some k=>
   have hh:k=j:=by simpa[he] using h
   subst k
   obtain ⟨_,pre,post,he',_⟩:=List.find?_eq_some_iff_append.mp he
   simp[he']

theorem target_within (f:CNF) (d:List Nat) (hd:d∈targetIndices f) :
 ∀ p∈d,Within (formulaWidth f) (formulaWidth f+2*f.flatten.length) p := by
 rcases List.mem_append.mp hd with hc|he
 · obtain ⟨ls,hl,hm⟩:=List.mem_flatten.mp hc
   obtain ⟨⟨s,c⟩,hr,rfl⟩:=List.mem_map.mp hl
   have hsc:=(clauseRoster_bound 0 f s c hr).2
   change s+c.length≤0+f.flatten.length at hsc
   change d∈indexedChain (indexedPairs (formulaWidth f) f.flatten.length s c) at hm
   exact indexedChain_within _ (indexed_pairs_within _ _ _ _ (by omega)) _ hm
 · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp he
   have hi':i<f.flatten.length:=List.mem_range.mp hi
   let v:=(f.flatten.getD i ⟨0,false⟩).zeroBasedName
   obtain ⟨j,hj⟩:=actual_next_exists f.flatten v i hi' rfl
   have hj':j<f.flatten.length:=((occurrence_member ..).mp (nextOccurrence_mem _ _ _ hj)).1
   have htarget:targetEdge f i=signedEdge (formulaWidth f) (i,j):=by
     unfold targetEdge
     change signedEdge (formulaWidth f) (i,(nextOccurrence (occurrenceGroup f.flatten v) i).getD i)=_
     rw[hj];rfl
   rw[htarget]
   intro p hp
   simp[signedEdge] at hp
   rcases hp with rfl|rfl
   · apply flip_within
     unfold Within copyPositive
     omega
   · unfold Within copyPositive
     omega

def rawFromIndex (n p:Nat) : Literal := ⟨p/2-n,decide (p%2=1)⟩
def structuralTarget (f:CNF) : CNF :=
 (targetIndices f).map (fun d=>d.map (rawFromIndex (formulaWidth f)))

theorem shift_raw_index (n p:Nat) (h:2*n≤p) :
 literalIndex (shiftLit n (rawFromIndex n p))=p := by
 unfold literalIndex shiftLit rawFromIndex
 change 2*(n+(p/2-n))+(if decide (p%2=1)=true then 1 else 0)=p
 by_cases hh:p%2=1 <;> simp[hh] <;> omega


theorem structural_shift_indices (f:CNF) :
 (shiftCNF (formulaWidth f) (structuralTarget f)).map (fun c=>c.map literalIndex)=targetIndices f := by
 unfold shiftCNF structuralTarget
 simp only [List.map_map]
 calc
   (targetIndices f).map ((fun c=>List.map literalIndex c) ∘
    ((fun c=>List.map (shiftLit (formulaWidth f)) c) ∘
     fun d=>List.map (rawFromIndex (formulaWidth f)) d)) =
      (targetIndices f).map id := by
        apply List.map_inj_left.mpr
        intro d hd
        simp only [Function.comp_apply,List.map_map,id_eq]
        calc
          d.map (literalIndex ∘ (shiftLit (formulaWidth f) ∘ rawFromIndex (formulaWidth f))) =
             d.map id := List.map_inj_left.mpr (fun p hp=>shift_raw_index _ _ (target_within f d hd p hp).1)
          _=d:=List.map_id _
   _=targetIndices f:=List.map_id _

theorem backward_base_raw_exact (f:CNF) :
 backBases f=rawMasks (shiftCNF (formulaWidth f) (structuralTarget f)++defs (backwardPlan f)) := by
 unfold backBases rawMasks
 rw [List.map_append,←structural_shift_indices f,List.map_map]
 congr 1
 apply List.map_inj_left.mpr
 intro c hc
 exact idxMask_clause c

theorem idxMask_cap (xs:List Nat) (cap:Nat) (h:∀ p∈xs,p<cap) :
 idxMask xs<2^cap := by
 induction xs with
 | nil=>exact Nat.pow_pos (by decide)
 | cons p xs ih=>
   apply Nat.or_lt_two_pow
   · exact Nat.pow_lt_pow_right (by decide) (h p (by simp))
   · exact ih (fun q hq=>h q (by simp[hq]))

theorem backPlan_bounds (n:Nat) (ls:List Literal) (s cnt:Nat) (h:s+cnt≤n) :
 ∀ g∈backPlan n ls s cnt,g.output<n ∧ ∀ i∈g.inputs,i<n+ls.length := by
 induction cnt generalizing s with
 | zero=>simp[backPlan]
 | succ cnt ih=>
   simp only [backPlan]
   intro g hg
   rcases List.mem_cons.mp hg with rfl|hg
   · cases he:firstIndex s ls
     · simp[Gate.output,Gate.inputs];omega
     · rename_i i
       have hi:=firstIndex_bound s ls i he
       simp[Gate.output,Gate.inputs]
       omega
   · exact ih (s+1) (by omega) g hg

theorem defs_member_gate (gs:List Gate) (c:List Literal) (hc:c∈defs gs) :
 ∃ g∈gs,c∈g.clauses := by
 induction gs with
 | nil=>simp[defs] at hc
 | cons g gs ih=>
   rcases List.mem_append.mp hc with hc|hc
   · exact ⟨g,by simp,hc⟩
   · obtain ⟨u,hu,hc⟩:=ih hc
     exact ⟨u,by simp[hu],hc⟩

theorem backward_base_cap (f:CNF) :
 ∀ m∈backBases f,m<2^(2*(formulaWidth f+2*f.flatten.length)) := by
 intro m hm
 rcases List.mem_append.mp hm with hm|hm
 · obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hm
   exact idxMask_cap d _ (fun p hp=>(target_within f d hd p hp).2)
 · obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hm
   obtain ⟨g,hg,hc⟩:=defs_member_gate _ c hc
   have hg':=backPlan_bounds (formulaWidth f) f.flatten 0 (formulaWidth f) (by omega) g hg
   rw [←idxMask_clause]
   apply idxMask_cap
   intro p hp
   obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hp
   have hs:=gate_clauses_support g c l hc hl
   have hn:l.zeroBasedName<formulaWidth f+2*f.flatten.length:=by
     rcases hs with he|he
     · rw[he];omega
     · have h:=hg'.2 _ he;omega
   unfold literalIndex
   split<;>omega

theorem backward_packets_unconditional (A:NumLaws) (f:CNF) :
 ∃ (ops:List Instr) (js:List Nat) (rs:List Row),
  let bs:=rawMasks (shiftCNF (formulaWidth f) (structuralTarget f)++defs (backwardPlan f))
  let w:=tapeWidth bs rs js f
  js.length=f.length ∧ compileOps bs (2*(formulaWidth f+2*f.flatten.length)) [] ops=some rs ∧
  evalCode proofCode (a6 (carrier rs.length) w (packFields w.size bs)
       (carrier bs.length) (packFields w.size (rowFields rs)) (2*(formulaWidth f+2*f.flatten.length)))=1 ∧
  evalCode goalCode (a5 (carrier f.length) w (packFields w.size (rowFields rs))
       (carrier rs.length) (packFields w.size (goalFields js f)))=1 := by
 rw [←backward_base_raw_exact f]
 exact backward_packets A f _ (backward_base_cap f)


theorem cap_literal (c:List Literal) (l:Literal) (hl:l∈c) (m:Nat)
 (h:clauseMask c<2^(2*m)) : l.zeroBasedName<m := by
 by_cases hn:l.zeroBasedName<m
 · exact hn
 · have hindex:2*m≤literalIndex l:=by unfold literalIndex;split<;>omega
   have hp:2^(2*m)≤2^(literalIndex l):=Nat.pow_le_pow_right (by decide) hindex
   have hh:(clauseMask c).testBit (literalIndex l)=false :=
     Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h hp)
   have ht: (clauseMask c).testBit (literalIndex l)=true:=
     (bit_test ..).mp (mask_member c l hl)
   exact False.elim (Bool.false_ne_true (hh.symm.trans ht))

theorem target_supported (f:CNF) :
 Supported (shiftCNF (formulaWidth f) (structuralTarget f)) (targetLive (formulaWidth f) f.flatten.length) := by
 intro c hc l hl
 have hd:c.map literalIndex∈targetIndices f:=by
   rw [←structural_shift_indices f]
   exact List.mem_map.mpr ⟨c,hc,rfl⟩
 have hp:literalIndex l∈c.map literalIndex:=List.mem_map.mpr ⟨l,hl,rfl⟩
 have h:=target_within f _ hd _ hp
 apply (targetLive_exact (formulaWidth f) f.flatten.length _).mpr
 right
 unfold Within literalIndex at h
 split at h <;> omega

theorem backbase_literals (f:CNF) :
 ∀ c∈(shiftCNF (formulaWidth f) (structuralTarget f)++defs (backwardPlan f)),
 ∀ l∈c,l.zeroBasedName<formulaWidth f+2*f.flatten.length := by
 intro c hc l hl
 have hm:clauseMask c∈backBases f:=by rw[backward_base_raw_exact];exact List.mem_map.mpr ⟨c,hc,rfl⟩
 exact cap_literal c l hl _ (backward_base_cap f _ hm)

theorem raw_backward_witness (A:NumLaws) (F K Z:Word) (f:CNF) (z:Word)
 (hf:RawParser.parse F=some f) (hk:RawParser.parse K=some (structuralTarget f))
 (hz:RawParser.stripMarker Z=some z) (hv:RawParser.verify K Z=true) :
 RawParser.verify F
  (bitWord (formulaWidth f)
      (fun i=>extend (backwardPlan f) (loadAssignment (formulaWidth f) z) (0+i))
      ++[true])=true := by
 let n:=formulaWidth f
 let L:=f.flatten.length
 let ks:=shiftCNF 0 f
 let bs:=shiftCNF n (structuralTarget f)++defs (backwardPlan f)
 let b:=rawMasks bs
 have hks:ks=f:=by
   unfold ks shiftCNF
   have hmap:∀ c:List Literal,c.map (shiftLit 0)=c:=by
     intro c
     calc
       c.map (shiftLit 0)=c.map id:=List.map_inj_left.mpr (fun l _=>by cases l;simp[shiftLit])
       _=c:=List.map_id _
   calc f.map (fun c=>List.map (shiftLit 0) c)=f.map id:=List.map_inj_left.mpr (fun c _=>hmap c)
        _=f:=List.map_id _
 obtain ⟨ops,js,rs,h⟩:=backward_packets_unconditional A f
 have h' : js.length=f.length ∧ compileOps b (2*(n+2*L)) [] ops=some rs ∧
    evalCode proofCode (a6 (carrier rs.length) (tapeWidth b rs js f)
       (packFields (tapeWidth b rs js f).size b) (carrier b.length)
       (packFields (tapeWidth b rs js f).size (rowFields rs)) (2*(n+2*L)))=1 ∧
    evalCode goalCode (a5 (carrier f.length) (tapeWidth b rs js f)
       (packFields (tapeWidth b rs js f).size (rowFields rs)) (carrier rs.length)
       (packFields (tapeWidth b rs js f).size (goalFields js f)))=1 := h
 let w:=tapeWidth b rs js f
 have hbd:∀ x∈b,x<2^w.size:=fun x hx=>paid_fields A _ _ (by simp[hx])
 have hgd:∀ x∈goalFields js f,x<2^w.size:=fun x hx=>paid_fields A _ _ (by simp[hx])
 have htarget:∀ c∈ks,∀ l∈c,l.zeroBasedName<n+2*L:=by
   intro c hc l hl
   rw[hks] at hc
   have hn:=literal_lt_width hc hl
   omega
 apply raw_receipt_transport A K F Z (structuralTarget f) f z n 0 (targetLive n L)
    (backwardPlan f) js w (carrier b.length) (carrier rs.length) (carrier f.length)
    (packFields w.size (rowFields rs)) (n+2*L) (2*(n+2*L))
    hk hf hz hv (backwardPlan_legal f) (target_supported f)
 · rw[carrier_size A];simp[b,bs,rawMasks]
 · rw[carrier_size A];change f.length=ks.length;rw[hks]
 · change js.length=ks.length;rw[hks];exact h'.1
 · exact hbd
 · change ∀ x∈goalFields js ks,x<2^w.size
   rw[hks];exact hgd
 · exact backbase_literals f
 · exact htarget
 · exact h'.2.2.1
 · change evalCode goalCode (a5 (carrier f.length) w (packFields w.size (rowFields rs))
       (carrier rs.length) (packFields w.size (goalFields js ks)))=1
   rw[hks];exact h'.2.2.2


-- Exact G2020 first-distinct signed occurrence selection for the forward
-- substitution list. Key is the old signed literal, not variable alone.
def selectFresh (seen:List Nat) : List (Nat×Nat)→List (Nat×Nat)
 | []=>[]
 | r::rs=>if r.2∈seen then selectFresh seen rs
           else r::selectFresh (r.2::seen) rs

theorem selectFresh_subset (seen:List Nat) (rs:List (Nat×Nat)) :
 ∀ r∈selectFresh seen rs,r∈rs := by
 induction rs generalizing seen with
 | nil=>simp[selectFresh]
 | cons r rs ih=>
   intro q hq
   by_cases h:r.2∈seen
   · simp only [selectFresh,if_pos h] at hq
     exact List.mem_cons.mpr (Or.inr (ih seen q hq))
   · simp only [selectFresh,if_neg h,List.mem_cons] at hq
     rcases hq with rfl|hh
     · simp
     · exact List.mem_cons.mpr (Or.inr (ih _ q hh))

theorem selectFresh_cover (seen:List Nat) (rs:List (Nat×Nat)) (x:Nat) :
 x∈(selectFresh seen rs).map Prod.snd ↔ x∈rs.map Prod.snd ∧ x∉seen := by
 induction rs generalizing seen with
 | nil=>simp[selectFresh]
 | cons r rs ih=>
   by_cases h:r.2∈seen
   · simp only [selectFresh,if_pos h,ih,List.map_cons,List.mem_cons]
     constructor
     · rintro ⟨hm,hn⟩;exact ⟨Or.inr hm,hn⟩
     · rintro ⟨hm,hn⟩
       rcases hm with rfl|hm
       · contradiction
       · exact ⟨hm,hn⟩
   · simp only [selectFresh,if_neg h,List.map_cons,List.mem_cons,ih]
     constructor
     · rintro (rfl|⟨hm,hn⟩)
       · exact ⟨Or.inl rfl,h⟩
       · exact ⟨Or.inr hm,fun he=>hn (Or.inr he)⟩
     · rintro ⟨hm,hn⟩
       rcases hm with rfl|hm
       · exact Or.inl rfl
       · by_cases he:x=r.2
         · exact Or.inl he
         · exact Or.inr ⟨hm,fun h=>Or.elim h he hn⟩

theorem selectFresh_nodup (seen:List Nat) (rs:List (Nat×Nat)) :
 ((selectFresh seen rs).map Prod.snd).Nodup := by
 induction rs generalizing seen with
 | nil=>simp[selectFresh]
 | cons r rs ih=>
   by_cases h:r.2∈seen
   · simpa [selectFresh,h] using ih seen
   · simp only [selectFresh,if_neg h,List.map_cons,List.nodup_cons]
     refine ⟨?_,ih _⟩
     intro hm
     exact ((selectFresh_cover (r.2::seen) rs r.2).mp hm).2 (by simp)

def forwardRules (n s:Nat) (c:List Literal) : List (Nat×Nat) :=
 (selectFresh [] (backRules n s c)).map (fun r=>(r.2,r.1))

theorem forwardRules_domain (n s:Nat) (c:List Literal) (p:Nat) :
 p∈(forwardRules n s c).map Prod.fst↔p∈c.map literalIndex := by
 unfold forwardRules
 rw [List.map_map]
 change p∈(selectFresh [] (backRules n s c)).map Prod.snd↔_
 rw [selectFresh_cover,backRules_snd]
 simp

theorem forwardRules_distinct (n s:Nat) (c:List Literal) :
 ((forwardRules n s c).map Prod.fst).Nodup := by
 unfold forwardRules
 rw [List.map_map]
 exact selectFresh_nodup [] _

theorem forwardRules_real (n s:Nat) (c:List Literal) (r:Nat×Nat)
 (hr:r∈forwardRules n s c) :
 ∃ j,∃ hj:j<c.length,r=(literalIndex c[j],signedCopy n (s+j) c[j].positive) := by
 obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hr
 obtain ⟨j,hj,rfl⟩:=backRules_member n s c q (selectFresh_subset [] _ q hq)
 exact ⟨j,hj,rfl⟩


def forwardBases (f:CNF) := f.map clauseMask++(defs (forwardPlan f)).map clauseMask

theorem copyPlan_mem_at (n start:Nat) (ls:List Literal) (i:Nat) (hi:i<ls.length) :
 Gate.copy (start+i) ls[i].zeroBasedName∈copyPlan n start ls := by
 induction ls generalizing start i with
 | nil=>simp at hi
 | cons l ls ih=>
   cases i with
   | zero=>simp[copyPlan]
   | succ i=>
     have hi':i<ls.length:=by simpa using hi
     apply List.mem_cons.mpr
     right
     simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 i] using ih (start+1) i hi'

theorem forward_def_derivable (f:CNF) (cap:Nat)
 (hcap:∀ x∈forwardBases f,x<2^cap) (g:Gate) (hg:g∈forwardPlan f) (c:List Literal) (hc:c∈g.clauses) :
 Derivable (forwardBases f) cap (c.map literalIndex) := by
 have hm:clauseMask c∈forwardBases f:=List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c,defs_contains _ _ hg _ hc,rfl⟩))
 rw [←idxMask_clause] at hm
 exact derive_base _ _ _ hm (hcap _ hm)

theorem forward_copy_rule (f:CNF) (cap:Nat)
 (hcap:∀ x∈forwardBases f,x<2^cap) (i:Nat) (hi:i<f.flatten.length) :
 let l:=f.flatten[i]
 Derivable (forwardBases f) cap [flipNum (literalIndex l),signedCopy (formulaWidth f) i l.positive] := by
 dsimp only
 let l:=f.flatten[i]
 let v:=l.zeroBasedName
 let n:=formulaWidth f
 have hg:Gate.copy (n+i) v∈forwardPlan f:=List.mem_append.mpr (Or.inl (copyPlan_mem_at n n f.flatten i hi))
 cases hs:l.positive
 · have h:=forward_def_derivable f cap hcap _ hg [neg (n+i),pos v] (by simp[Gate.clauses])
   have he:flipNum (literalIndex l)=2*v+1:=by unfold literalIndex flipNum; simp[hs,v]
   rw [he]
   change Derivable (forwardBases f) cap [2*v+1,signedCopy n i false]
   exact derive_reorder h (by intro j;simp[literalIndex,pos,neg,or_comm,signedCopy])
 · have h:=forward_def_derivable f cap hcap _ hg [pos (n+i),neg v] (by simp[Gate.clauses])
   have he:flipNum (literalIndex l)=2*v:=by simp[literalIndex,hs,v,flip_positive]
   rw[he]
   change Derivable (forwardBases f) cap [2*v,signedCopy n i true]
   exact derive_reorder h (by intro j;simp[literalIndex,pos,neg,or_comm,signedCopy])

theorem global_forward_copies (A:NumLaws) (f:CNF) (cap:Nat)
 (hcap:∀ x∈forwardBases f,x<2^cap)
 (hbig:2*(formulaWidth f+2*f.flatten.length)≤cap)
 (s:Nat) (c:List Literal) (hc:c∈f) (hs:(s,c)∈clauseRoster 0 f) :
 Derivable (forwardBases f) cap ((indexedPairs (formulaWidth f) f.flatten.length s c).map Prod.fst) := by
 let n:=formulaWidth f
 let L:=f.flatten.length
 let rules:=forwardRules n s c
 let copies:=(indexedPairs n L s c).map Prod.fst
 have hsrc:Derivable (forwardBases f) cap (c.map literalIndex):=by
   have hm:clauseMask c∈forwardBases f:=List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c,hc,rfl⟩))
   rw[←idxMask_clause] at hm
   exact derive_base _ _ _ hm (hcap _ hm)
 have hdis:∀ r∈rules,r.2∉c.map literalIndex ∧ r.2≠flipNum r.1:=by
   intro r hr
   obtain ⟨j,hj,rfl⟩:=forwardRules_real n s c r hr
   constructor
   · intro hm
     obtain ⟨l,hl,he⟩:=List.mem_map.mp hm
     have hn:l.zeroBasedName<n:=literal_lt_width hc hl
     unfold literalIndex signedCopy at he
     split at he <;> split at he <;> omega
   · have hn:c[j].zeroBasedName<n:=literal_lt_width hc (List.getElem_mem hj)
     unfold literalIndex signedCopy flipNum
     split <;> omega
 have hp:∀ r∈rules,Derivable (forwardBases f) cap [flipNum r.1,r.2]:=by
   intro r hr
   obtain ⟨j,hj,rfl⟩:=forwardRules_real n s c r hr
   obtain ⟨hi,he⟩:=clauseRoster_get 0 f s c hs j hj
   have hi':s+j<f.flatten.length:=by simpa using hi
   have he':f.flatten[s+j]=c[j]:=by simpa using he
   simpa only [he'] using forward_copy_rule f cap hcap (s+j) hi'
 have hstep:=substitute_from_empty hsrc (fun i=>(forwardRules_domain n s c i).symm) (forwardRules_distinct n s c) hdis hp
 have hinc:∀ i∈rules.map Prod.snd,i∈copies:=by
   intro i hi
   obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hi
   obtain ⟨j,hj,rfl⟩:=forwardRules_real n s c r hr
   have hj':j<(indexedPairs n L s c).length:=by simpa[indexedPairs_length] using hj
   have hm: (indexedPairs n L s c)[j]∈indexedPairs n L s c:=List.getElem_mem hj'
   exact List.mem_map.mpr ⟨_,hm,by rw[indexedPairs_get n L s c j hj']⟩
 have hfit:idxMask copies<2^cap:=by
   apply idxMask_cap
   intro i hi
   obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hi
   have hbound:=(indexed_pairs_within n L s c (by have h:=(clauseRoster_bound 0 f s c hs).2;omega) z hz).1.2
   omega
 exact derive_weak A hstep hinc hfit

#print axioms target_chain_mem
#print axioms target_edge_mem
#print axioms back_input_derivable
#print axioms defs_contains
#print axioms back_def_derivable
#print axioms backPlan_copy_mem
#print axioms global_backward_copy_rules
#print axioms backRules_fst
#print axioms backRules_snd
#print axioms backRules_member
#print axioms clauseRoster_covers
#print axioms backward_all
#print axioms backward_packets
#print axioms flip_within
#print axioms indexed_pairs_within
#print axioms chainSuffix_within
#print axioms indexedChain_within
#print axioms nextOccurrence_mem
#print axioms target_within
#print axioms shift_raw_index
#print axioms structural_shift_indices
#print axioms backward_base_raw_exact
#print axioms idxMask_cap
#print axioms backPlan_bounds
#print axioms defs_member_gate
#print axioms backward_base_cap
#print axioms backward_packets_unconditional
#print axioms cap_literal
#print axioms target_supported
#print axioms backbase_literals
#print axioms raw_backward_witness
#print axioms selectFresh_subset
#print axioms selectFresh_cover
#print axioms selectFresh_nodup
#print axioms forwardRules_domain
#print axioms forwardRules_distinct
#print axioms forwardRules_real
#print axioms copyPlan_mem_at
#print axioms forward_def_derivable
#print axioms forward_copy_rule
#print axioms global_forward_copies
end
end ATG.G2092
