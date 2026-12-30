import Address
namespace ATG.G2084
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.PaperII
noncomputable section
set_option maxHeartbeats 5000000

def signedCopy (n i:Nat) (b:Bool) := 2*(n+i)+(if b then 1 else 0)
def auxPositive (n L i:Nat) := 2*(n+L+i)+1
def indexedPairs (n L start:Nat) : List Literal→List (Nat×Nat)
 | []=>[]
 | l::ls=>(signedCopy n start l.positive,auxPositive n L start)::indexedPairs n L (start+1) ls

theorem indexedPairs_length (n L start:Nat) (c:List Literal) :
 (indexedPairs n L start c).length=c.length := by
 induction c generalizing start with
 | nil=>rfl
 | cons l ls ih=>simp[indexedPairs,ih]

theorem indexedPairs_member (n L start:Nat) (c:List Literal) (z:Nat×Nat)
 (h:z∈indexedPairs n L start c) :
 ∃ i b,start≤i ∧ i<start+c.length ∧ z=(signedCopy n i b,auxPositive n L i) := by
 induction c generalizing start with
 | nil=>simp[indexedPairs] at h
 | cons l ls ih=>
   simp only [indexedPairs,List.mem_cons] at h
   rcases h with rfl|h
   · exact ⟨start,l.positive,by omega,by simp,rfl⟩
   · obtain ⟨i,b,hi,hj,he⟩:=ih (start+1) h
     exact ⟨i,b,by omega,by simp at hj ⊢;omega,he⟩

theorem indexedPair_copy_bound (n L start:Nat) (c:List Literal) (z:Nat×Nat)
 (h:z∈indexedPairs n L start c) (hL:start+c.length≤L) :
 z.1<2*(n+L) := by
 obtain ⟨i,b,hi,hj,rfl⟩:=indexedPairs_member n L start c z h
 unfold signedCopy
 cases b <;> simp <;> omega
theorem indexedPair_aux_bound (n L start:Nat) (c:List Literal) (z:Nat×Nat)
 (h:z∈indexedPairs n L start c) : 2*(n+L)≤z.2 ∧ 2*(n+L)≤flipNum z.2 ∧ z.2%2=1 := by
 obtain ⟨i,b,hi,hj,rfl⟩:=indexedPairs_member n L start c z h
 change 2*(n+L)≤auxPositive n L i ∧ 2*(n+L)≤flipNum (auxPositive n L i) ∧ auxPositive n L i%2=1
 unfold auxPositive
 rw [flip_positive]
 omega
theorem indexedPairs_fresh (n L start:Nat) (c:List Literal) (hL:start+c.length≤L) :
 ∀ p∈(indexedPairs n L start c).map Prod.snd,
 p∉(indexedPairs n L start c).map Prod.fst ∧
 flipNum p∉(indexedPairs n L start c).map Prod.fst := by
 intro p hp
 obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
 have hb:=indexedPair_aux_bound n L start c u hu
 constructor <;> intro h
 · obtain ⟨z,hz,he⟩:=List.mem_map.mp h
   have hc:=indexedPair_copy_bound n L start c z hz hL
   omega
 · obtain ⟨z,hz,he⟩:=List.mem_map.mp h
   have hc:=indexedPair_copy_bound n L start c z hz hL
   omega
theorem indexedPairs_aux_disjoint (n L start:Nat) (c:List Literal) :
 ∀ p∈(indexedPairs n L start c).map Prod.snd,
 ∀ q∈(indexedPairs n L start c).map Prod.snd,q≠flipNum p := by
 intro p hp q hq
 obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
 obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hq
 have hu':=(indexedPair_aux_bound n L start c u hu).2.2
 have hz':=(indexedPair_aux_bound n L start c z hz).2.2
 intro h
 unfold flipNum at h
 omega

-- Exactly D2010's chain clauses in signed-index coordinates after
-- shifting normalized names by source width. Empty raw clause stays empty.
def indexedChain : List (Nat×Nat)→List (List Nat)
 | []=>[[]]
 | (l,p)::rest=>[l,p]::(chainSuffix p rest++[[flipNum (finalAux p rest)]])

theorem actual_backward_chain {bs cap} (n L start:Nat) (c:List Literal)
 (hL:start+c.length≤L)
 (hbase:∀ d∈indexedChain (indexedPairs n L start c),Derivable bs cap d) :
 Derivable bs cap ((indexedPairs n L start c).map Prod.fst) := by
 have hf:=indexedPairs_fresh n L start c hL
 have hd:=indexedPairs_aux_disjoint n L start c
 cases he:indexedPairs n L start c with
 | nil=>exact hbase [] (by simp[he,indexedChain])
 | cons z zs=>
   obtain ⟨l,p⟩:=z
   rw [he] at hf hd
   change Derivable bs cap (l::litSeq zs)
   apply backward_chain_receipt l p zs
   · exact hbase [l,p] (by simp[he,indexedChain])
   · intro d hd'
     exact hbase d (by simp[he,indexedChain,hd'])
   · exact hbase [flipNum (finalAux p zs)] (by simp[he,indexedChain])
   · simpa [litSeq] using hf
   · simpa using hd

-- Whole raw clause roster with exact global occurrence starts.
def clauseRoster (start:Nat) : CNF→List (Nat×List Literal)
 | []=>[]
 | c::cs=>(start,c)::clauseRoster (start+c.length) cs

theorem clauseRoster_bound (start:Nat) (f:CNF) (s:Nat) (c:List Literal)
 (h:(s,c)∈clauseRoster start f) : start≤s ∧ s+c.length≤start+f.flatten.length := by
 induction f generalizing start with
 | nil=>simp[clauseRoster] at h
 | cons a f ih=>
   simp only [clauseRoster,List.mem_cons,Prod.mk.injEq] at h
   rcases h with ⟨rfl,rfl⟩|h
   · simp
   · obtain ⟨h1,h2⟩:=ih (start+a.length) h
     simp only [List.flatten_cons,List.length_append]
     omega

theorem global_backward_chain {bs cap} (n:Nat) (f:CNF) (s:Nat) (c:List Literal)
 (hc:(s,c)∈clauseRoster 0 f)
 (hbase:∀ d∈indexedChain (indexedPairs n f.flatten.length s c),Derivable bs cap d):
 Derivable bs cap ((indexedPairs n f.flatten.length s c).map Prod.fst) := by
 apply actual_backward_chain n f.flatten.length s c
 · have h:= (clauseRoster_bound 0 f s c hc).2
   omega
 · exact hbase


theorem indexedPairs_get (n L start:Nat) (c:List Literal) (j:Nat)
 (hj:j<(indexedPairs n L start c).length) :
 (indexedPairs n L start c)[j]=
 (signedCopy n (start+j) (c[j]'(by simpa[indexedPairs_length] using hj)).positive,
  auxPositive n L (start+j)) := by
 induction c generalizing start j with
 | nil=>simp[indexedPairs] at hj
 | cons l ls ih=>
   cases j with
   | zero=>rfl
   | succ j=>
     have h:j<(indexedPairs n L (start+1) ls).length:=by simpa[indexedPairs] using hj
     have hh:=ih (start+1) j h
     simpa only [indexedPairs,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using hh

theorem clauseRoster_get (start:Nat) (f:CNF) (s:Nat) (c:List Literal)
 (h:(s,c)∈clauseRoster start f) (j:Nat) (hj:j<c.length) :
 ∃ hidx:s-start+j<f.flatten.length,f.flatten[s-start+j]=c[j] := by
 induction f generalizing start with
 | nil=>simp[clauseRoster] at h
 | cons a f ih=>
   simp only [clauseRoster,List.mem_cons,Prod.mk.injEq] at h
   rcases h with ⟨rfl,rfl⟩|h
   · refine ⟨by simp;omega,?_⟩
     simp only [Nat.sub_self,Nat.zero_add,List.flatten_cons]
     exact List.getElem_append_left hj
   · obtain ⟨hidx,he⟩:=ih (start+a.length) h
     have hb:=(clauseRoster_bound (start+a.length) f s c h).1
     have heq:s-start+j=a.length+(s-(start+a.length)+j):=by omega
     refine ⟨by rw[heq];simp only [List.flatten_cons,List.length_append];omega,?_⟩
     simp only [List.flatten_cons]
     rw [List.getElem_append_right (by omega : a.length≤s-start+j)]
     have hh:s-start+j-a.length=s-(start+a.length)+j:=by omega
     simpa [hh] using he

theorem actual_occurrence_index (n:Nat) (f:CNF) (s:Nat) (c:List Literal)
 (hc:(s,c)∈clauseRoster 0 f) (j:Nat) (hj:j<(indexedPairs n f.flatten.length s c).length) :
 ∃ hidx:s+j<f.flatten.length,
 (indexedPairs n f.flatten.length s c)[j]=
 (signedCopy n (s+j) f.flatten[s+j].positive,auxPositive n f.flatten.length (s+j)) ∧
 (f.flatten[s+j]).zeroBasedName=(c[j]'(by simpa[indexedPairs_length] using hj)).zeroBasedName := by
 have hcl:j<c.length:=by simpa[indexedPairs_length] using hj
 obtain ⟨hidx,he⟩:=clauseRoster_get 0 f s c hc j hcl
 have hi:s+j<f.flatten.length:=by simpa using hidx
 have hget:f.flatten[s+j]=c[j]:=by simpa using he
 exact ⟨hi,by rw[hget];exact indexedPairs_get n f.flatten.length s c j hj,by rw[hget]⟩

theorem indexed_copy_nodup (n L s:Nat) (c:List Literal) :
 ((indexedPairs n L s c).map Prod.fst).Nodup := by
 apply List.pairwise_iff_getElem.mpr
 intro i j hi hj hij
 have hi':i<(indexedPairs n L s c).length:=by simpa using hi
 have hj':j<(indexedPairs n L s c).length:=by simpa using hj
 rw [List.getElem_map,List.getElem_map,indexedPairs_get n L s c i hi',indexedPairs_get n L s c j hj']
 change signedCopy n (s+i) _≠signedCopy n (s+j) _
 unfold signedCopy
 have h1 : (if (c[i]'(by simpa[indexedPairs_length] using hi')).positive then 1 else 0)≤1:=by split<;>omega
 have h2 : (if (c[j]'(by simpa[indexedPairs_length] using hj')).positive then 1 else 0)≤1:=by split<;>omega
 omega

#print axioms indexedPairs_length
#print axioms indexedPairs_member
#print axioms indexedPair_copy_bound
#print axioms indexedPair_aux_bound
#print axioms indexedPairs_fresh
#print axioms indexedPairs_aux_disjoint
#print axioms actual_backward_chain
#print axioms clauseRoster_bound
#print axioms global_backward_chain
#print axioms indexedPairs_get
#print axioms clauseRoster_get
#print axioms actual_occurrence_index
#print axioms indexed_copy_nodup
end
end ATG.G2084
