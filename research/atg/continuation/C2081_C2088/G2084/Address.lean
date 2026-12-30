import Cycle
import Occurrence
namespace ATG.G2084
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.PaperII
noncomputable section
set_option maxHeartbeats 5000000

theorem next_split_member (n i j:Nat) (pre post:List Nat)
 (h:(pre++i::post).Pairwise (·<·))
 (hj:nextOccurrence (pre++i::post) i=some j) :
 [flipNum (copyPositive n i),copyPositive n j]∈cycleEdges ((pre++i::post).map (copyPositive n)) := by
 rw [next_split pre post i h] at hj
 cases pre with
 | nil=>
   cases post with
   | nil=>
     simp at hj
     subst j
     simp[cycleEdges,pathEdges]
   | cons u us=>
     simp at hj
     subst j
     simp[cycleEdges,pathEdges]
 | cons a as=>
   change [flipNum (copyPositive n i),copyPositive n j]∈
     pathEdges (copyPositive n a) (((as++i::post).map (copyPositive n))++[copyPositive n a])
   rw [show ((as++i::post).map (copyPositive n))++[copyPositive n a]
     =(as.map (copyPositive n)++[copyPositive n i])++(post.map (copyPositive n)++[copyPositive n a])
     by simp[List.map_append,List.append_assoc],
     pathEdges_append,pathLast_single]
   apply List.mem_append.mpr
   right
   cases post with
   | nil=>
     simp at hj
     subst j
     simp[pathEdges]
   | cons u us=>
     simp at hj
     subst j
     simp[pathEdges]

theorem actual_next_edge (n:Nat) (ls:List Literal) (v i j:Nat)
 (hi:i<ls.length) (hv:(ls.getD i ⟨0,false⟩).zeroBasedName=v)
 (hj:nextOccurrence (occurrenceGroup ls v) i=some j) :
 [flipNum (copyPositive n i),copyPositive n j]∈cycleEdges (occurrenceRoster n ls v) := by
 have hm: i∈occurrenceGroup ls v:=(occurrence_member ..).mpr ⟨hi,hv⟩
 obtain ⟨pre,post,he⟩:=split_member i (occurrenceGroup ls v) hm
 have hord:=occurrence_order ls v
 rw [he] at hord hj
 unfold occurrenceRoster
 rw [he]
 exact next_split_member n i j pre post hord hj

theorem actual_next_exists (ls:List Literal) (v i:Nat)
 (hi:i<ls.length) (hv:(ls.getD i ⟨0,false⟩).zeroBasedName=v) :
 ∃ j,nextOccurrence (occurrenceGroup ls v) i=some j := by
 have hm: i∈occurrenceGroup ls v:=(occurrence_member ..).mpr ⟨hi,hv⟩
 obtain ⟨pre,post,he⟩:=split_member i (occurrenceGroup ls v) hm
 have hord:=occurrence_order ls v
 rw [he] at hord ⊢
 rw [next_split pre post i hord]
 cases post with
 | nil=>cases pre <;> simp
 | cons a as=>exact ⟨a,rfl⟩

theorem actual_representative_signed {bs cap} (n:Nat) (ls:List Literal) (v i r:Nat)
 (hi:i<ls.length) (hv:(ls.getD i ⟨0,false⟩).zeroBasedName=v)
 (hr:firstIndex v ls=some r)
 (hbase:∀ c∈cycleEdges (occurrenceRoster n ls v),Derivable bs cap c)
 (hrx:Derivable bs cap [flipNum (copyPositive n r),2*v+1])
 (hxr:Derivable bs cap [flipNum (2*v+1),copyPositive n r]) :
 Derivable bs cap [flipNum (copyPositive n i),2*v+1] ∧
 Derivable bs cap [copyPositive n i,flipNum (2*v+1)] := by
 have hhead:(occurrenceGroup ls v).head?=some r:=(occurrence_head_eq ls v).trans hr
 obtain ⟨rest,he⟩:=List.head?_eq_some_iff.mp hhead
 have hg:occurrenceRoster n ls v=copyPositive n r::rest.map (copyPositive n):=by
   simp [occurrenceRoster,he]
 have hmem:=occurrence_roster_match n ls v i hi hv
 have hdis:=roster_disjoint n ls v
 rw [hg] at hmem hdis hbase
 apply representative_substitution (copyPositive n r) (copyPositive n i) (2*v+1) (rest.map (copyPositive n)) hmem hbase hdis
 · intro a ha
   have hroster:a∈occurrenceRoster n ls v:=by rw [hg];exact ha
   obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hroster
   rw [copyPositive_flip,flip_positive]
   unfold copyPositive
   omega
 · exact hrx
 · exact hxr


def cyclePairsFrom (head a:Nat) : List Nat→List (Nat×Nat)
 | []=>[(a,head)]
 | b::bs=>(a,b)::cyclePairsFrom head b bs
def cyclePairs : List Nat→List (Nat×Nat)
 | []=>[]
 | a::xs=>cyclePairsFrom a a xs
def signedEdge (n:Nat) (ij:Nat×Nat) : List Nat :=
 [flipNum (copyPositive n ij.1),copyPositive n ij.2]

theorem cycle_pairs_map (n a head:Nat) (xs:List Nat) :
 (cyclePairsFrom head a xs).map (signedEdge n)=
 pathEdges (copyPositive n a) (xs.map (copyPositive n)++[copyPositive n head]) := by
 induction xs generalizing a with
 | nil=>rfl
 | cons b xs ih=>simp[cyclePairsFrom,signedEdge,pathEdges,ih]
theorem cycle_edges_pairs (n:Nat) (group:List Nat) :
 (cyclePairs group).map (signedEdge n)=cycleEdges (group.map (copyPositive n)) := by
 cases group with
 | nil=>rfl
 | cons a xs=>exact cycle_pairs_map n a a xs

theorem cycle_pair_split (head a i j:Nat) (xs:List Nat)
 (h:(i,j)∈cyclePairsFrom head a xs) :
 ∃ pre post,a::xs=pre++i::post ∧ post.head?.or (some head)=some j := by
 induction xs generalizing a with
 | nil=>
   simp[cyclePairsFrom] at h
   obtain ⟨rfl,rfl⟩:=h
   exact ⟨[],[],rfl,rfl⟩
 | cons b xs ih=>
   simp only [cyclePairsFrom,List.mem_cons,Prod.mk.injEq] at h
   rcases h with ⟨rfl,rfl⟩|h
   · exact ⟨[],_::xs,rfl,rfl⟩
   · obtain ⟨pre,post,he,hh⟩:=ih b h
     exact ⟨a::pre,post,by simp[←he],hh⟩

theorem cycle_pair_actual_next (group:List Nat) (i j:Nat)
 (hord:group.Pairwise (·<·)) (h:(i,j)∈cyclePairs group) :
 i∈group ∧ nextOccurrence group i=some j := by
 cases group with
 | nil=>simp[cyclePairs] at h
 | cons a xs=>
   obtain ⟨pre,post,he,hh⟩:=cycle_pair_split a a i j xs h
   have hm:i∈a::xs:=by rw[he];simp
   refine ⟨hm,?_⟩
   have hhead: (pre++i::post).head?=some a:=by rw[←he];rfl
   rw [he] at hord ⊢
   rw [next_split pre post i hord,hhead]
   exact hh

-- Converse of actual_next_edge: every roster edge arises from exactly
-- the source-style per-occurrence successor rule. Thus no fake path edge
-- is assumed by the verified backward representative proof.
theorem roster_edge_actual (n:Nat) (ls:List Literal) (v:Nat) (c:List Nat)
 (hc:c∈cycleEdges (occurrenceRoster n ls v)) :
 ∃ i j, i<ls.length ∧ (ls.getD i ⟨0,false⟩).zeroBasedName=v ∧
 nextOccurrence (occurrenceGroup ls v) i=some j ∧ c=signedEdge n (i,j) := by
 unfold occurrenceRoster at hc
 rw [←cycle_edges_pairs] at hc
 obtain ⟨⟨i,j⟩,hm,rfl⟩:=List.mem_map.mp hc
 have h:=cycle_pair_actual_next _ i j (occurrence_order ls v) hm
 have hi:=(occurrence_member ls v i).mp h.1
 exact ⟨i,j,hi.1,hi.2,h.2,rfl⟩

-- Exact global roster proof premise can now be discharged from the
-- actual per-occurrence edge list; order of target output irrelevant
-- for derivability, but every edge is a real group successor.
theorem actual_representative_from_edges {bs cap} (n:Nat) (ls:List Literal) (v i r:Nat)
 (hi:i<ls.length) (hv:(ls.getD i ⟨0,false⟩).zeroBasedName=v)
 (hr:firstIndex v ls=some r)
 (hedges:∀ a b, a<ls.length → (ls.getD a ⟨0,false⟩).zeroBasedName=v →
    nextOccurrence (occurrenceGroup ls v) a=some b → Derivable bs cap (signedEdge n (a,b)))
 (hrx:Derivable bs cap [flipNum (copyPositive n r),2*v+1])
 (hxr:Derivable bs cap [flipNum (2*v+1),copyPositive n r]) :
 Derivable bs cap [flipNum (copyPositive n i),2*v+1] ∧
 Derivable bs cap [copyPositive n i,flipNum (2*v+1)] := by
 apply actual_representative_signed n ls v i r hi hv hr _ hrx hxr
 intro c hc
 obtain ⟨a,b,ha,hv,hn,rfl⟩:=roster_edge_actual n ls v c hc
 exact hedges a b ha hv hn

#print axioms next_split_member
#print axioms actual_next_edge
#print axioms actual_next_exists
#print axioms actual_representative_signed
#print axioms cycle_pairs_map
#print axioms cycle_edges_pairs
#print axioms cycle_pair_split
#print axioms cycle_pair_actual_next
#print axioms roster_edge_actual
#print axioms actual_representative_from_edges
end
end ATG.G2084
