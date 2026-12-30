import Producer
namespace ATG.G2084
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.PaperII
noncomputable section
set_option maxHeartbeats 5000000

def occurrenceGroup (ls:List Literal) (v:Nat) : List Nat :=
 (List.range ls.length).filter (fun i=>(ls.getD i ⟨0,false⟩).zeroBasedName==v)

theorem occurrence_member (ls:List Literal) (v i:Nat) :
 i∈occurrenceGroup ls v ↔ i<ls.length ∧ (ls.getD i ⟨0,false⟩).zeroBasedName=v := by
 simp[occurrenceGroup,List.mem_filter]
theorem occurrence_order (ls:List Literal) (v:Nat) :
 (occurrenceGroup ls v).Pairwise (·<·) := List.Pairwise.filter _ List.pairwise_lt_range
theorem occurrence_nodup (ls:List Literal) (v:Nat) :
 (occurrenceGroup ls v).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range

theorem occurrence_head_eq (ls:List Literal) (v:Nat) :
 (occurrenceGroup ls v).head?=firstIndex v ls := by
 cases hi:firstIndex v ls with
 | none=>
   have he:occurrenceGroup ls v=[]:=by
     cases hg:occurrenceGroup ls v with
     | nil=>rfl
     | cons i rest=>
       have hm:i∈occurrenceGroup ls v:=by simp[hg]
       have hm':= (occurrence_member ls v i).mp hm
       have hname:(ls[i]).zeroBasedName=v:=by
         simpa [List.getD_eq_getElem?_getD,hm'.1] using hm'.2
       exact False.elim (((firstIndex_none v ls).mp hi) ls[i] (List.getElem_mem hm'.1) hname)
   simp[he]
 | some i=>
   have hib:=firstIndex_bound v ls i hi
   have hin:=firstIndex_name v ls i hi
   have him:i∈occurrenceGroup ls v:=(occurrence_member ls v i).mpr ⟨hib,hin⟩
   cases hg:occurrenceGroup ls v with
   | nil=>simp[hg] at him
   | cons r rest=>
     have hr:r∈occurrenceGroup ls v:=by simp[hg]
     have hname:=(occurrence_member ls v r).mp hr
     have hle:i≤r:=by
       by_cases h:r<i
       · exact False.elim ((firstIndex_least v ls i hi r h) hname.2)
       · omega
     have horder:=occurrence_order ls v
     rw [hg] at horder him
     have hge:r≤i:=by
       rcases List.mem_cons.mp him with rfl|hm
       · omega
       · have hh:=(List.pairwise_cons.mp horder).1 i hm
         omega
     have hri:r=i:=by omega
     simp[hri]

-- The physical D2010 successor searches for the next occurrence after i,
-- falling back to the first index on the cycle.
def nextOccurrence (group:List Nat) (i:Nat) : Option Nat :=
 (group.find? (fun j=>i<j)).or group.head?

theorem next_split (pre post:List Nat) (i:Nat)
 (h:(pre++i::post).Pairwise (·<·)) :
 nextOccurrence (pre++i::post) i=post.head?.or (pre++i::post).head? := by
 have hpre:∀ j∈pre,j<i:=fun j hj=>(List.pairwise_append.mp h).2.2 j hj i (by simp)
 have hpost:∀ j∈post,i<j:=(List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1
 have hnone:pre.find? (fun j=>i<j)=none:=(List.find?_eq_none).mpr (fun j hj=>by
   simp;have hh:=hpre j hj;omega)
 unfold nextOccurrence
 rw [List.find?_append,hnone]
 cases post with
 | nil=>simp
 | cons j js=>
   have hh:=hpost j (by simp)
   simp[hh]

-- Actual positive signed index of a D2010 copy, shifted into the
-- combined source/target proof namespace by the original width n.
def copyPositive (n i:Nat) := 2*(n+i)+1
def occurrenceRoster (n:Nat) (ls:List Literal) (v:Nat) :=
 (occurrenceGroup ls v).map (copyPositive n)

theorem copyPositive_flip (n i:Nat) : flipNum (copyPositive n i)=2*(n+i) := by
 unfold copyPositive;rw[flip_positive]
theorem roster_disjoint (n:Nat) (ls:List Literal) (v:Nat) :
 ∀ a∈occurrenceRoster n ls v,∀ b∈occurrenceRoster n ls v,b≠flipNum a := by
 intro a ha b hb
 obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
 obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hb
 rw [copyPositive_flip]
 unfold copyPositive
 omega

theorem occurrence_roster_match (n:Nat) (ls:List Literal) (v i:Nat)
 (hi:i<ls.length) (hv:(ls.getD i ⟨0,false⟩).zeroBasedName=v) :
 copyPositive n i∈occurrenceRoster n ls v :=
 List.mem_map.mpr ⟨i,(occurrence_member ..).mpr ⟨hi,hv⟩,rfl⟩

#print axioms occurrence_member
#print axioms occurrence_order
#print axioms occurrence_nodup
#print axioms occurrence_head_eq
#print axioms next_split
#print axioms copyPositive_flip
#print axioms roster_disjoint
#print axioms occurrence_roster_match
end
end ATG.G2084
