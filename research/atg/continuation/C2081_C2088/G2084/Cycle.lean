import Producer
namespace ATG.G2084
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.PaperII
noncomputable section
set_option maxHeartbeats 5000000

-- Exact path decomposition: actual adjacent pairs along the supplied
-- finite cyclic occurrence roster. No assumption of transitive closure.
theorem pathLast_append (a:Nat) (xs ys:List Nat) :
 pathLast a (xs++ys)=pathLast (pathLast a xs) ys := by
 induction xs generalizing a with
 | nil=>rfl
 | cons x xs ih=>exact ih x

theorem pathEdges_append (a:Nat) (xs ys:List Nat) :
 pathEdges a (xs++ys)=pathEdges a xs++pathEdges (pathLast a xs) ys := by
 induction xs generalizing a with
 | nil=>rfl
 | cons x xs ih=>simp[pathEdges,pathLast,ih]

theorem pathLast_single (a:Nat) (xs:List Nat) (x:Nat) :
 pathLast a (xs++[x])=x := by rw [pathLast_append];rfl

theorem split_member {α:Type} (x:α) (xs:List α) (h:x∈xs) :
 ∃ pre post, xs=pre++x::post := by
 induction xs with
 | nil=>simp at h
 | cons y ys ih=>
   rcases List.mem_cons.mp h with rfl|h
   · exact ⟨[],ys,rfl⟩
   · obtain ⟨pre,post,he⟩:=ih h
     exact ⟨y::pre,post,by simp[he]⟩

def cycleEdges : List Nat→List (List Nat)
 | []=>[]
 | a::xs=>pathEdges a (xs++[a])

theorem cycle_paths {bs cap} (r i:Nat) (xs:List Nat) (hi:i∈xs)
 (hbase:∀ c∈cycleEdges (r::xs),Derivable bs cap c)
 (hpos:∀ a∈r::xs,∀ b∈r::xs,b≠flipNum a) :
 Derivable bs cap [flipNum r,i] ∧ Derivable bs cap [flipNum i,r] := by
 obtain ⟨pre,post,rfl⟩:=split_member i xs hi
 have hglob : cycleEdges (r::(pre++i::post))=
   pathEdges r (pre++[i])++pathEdges i (post++[r]) := by
   change pathEdges r ((pre++i::post)++[r])= _
   rw [show (pre++i::post)++[r]=(pre++[i])++(post++[r]) by simp[List.append_assoc],
       pathEdges_append,pathLast_single]
 have hpre (c:List Nat) (hc:c∈pathEdges r (pre++[i])) : Derivable bs cap c := by
   apply hbase c
   rw [hglob]
   exact List.mem_append.mpr (Or.inl hc)
 have hpost (c:List Nat) (hc:c∈pathEdges i (post++[r])) : Derivable bs cap c := by
   apply hbase c
   rw [hglob]
   exact List.mem_append.mpr (Or.inr hc)
 constructor
 · cases pre with
   | nil=>exact hpre _ (by simp[pathEdges])
   | cons a as=>
     have hp:∀ u∈r::a::(as++[i]),∀ v∈r::a::(as++[i]),v≠flipNum u:=by
       intro u hu v hv
       apply hpos u _ v _
       · simp at hu ⊢;rcases hu with rfl|rfl|hh|rfl <;> simp_all
       · simp at hv ⊢;rcases hv with rfl|rfl|hh|rfl <;> simp_all
     have hh:=implication_path r a (as++[i]) hpre hp
     rw [pathLast_single] at hh
     exact hh
 · cases post with
   | nil=>exact hpost _ (by simp[pathEdges])
   | cons a as=>
     have hp:∀ u∈i::a::(as++[r]),∀ v∈i::a::(as++[r]),v≠flipNum u:=by
       intro u hu v hv
       apply hpos u _ v _
       · simp at hu ⊢;rcases hu with rfl|rfl|hh|rfl <;> simp_all
       · simp at hv ⊢;rcases hv with rfl|rfl|hh|rfl <;> simp_all
     have hh:=implication_path i a (as++[r]) hpost hp
     rw [pathLast_single] at hh
     exact hh

-- Exact signed copy substitutions required by G2020 backward receipts.
theorem representative_substitution {bs cap} (r i x:Nat) (xs:List Nat)
 (hi:i∈r::xs)
 (hbase:∀ c∈cycleEdges (r::xs),Derivable bs cap c)
 (hpos:∀ a∈r::xs,∀ b∈r::xs,b≠flipNum a)
 (hpx:∀ a∈r::xs,x≠flipNum a ∧ a≠flipNum x)
 (hrx:Derivable bs cap [flipNum r,x]) (hxr:Derivable bs cap [flipNum x,r]) :
 Derivable bs cap [flipNum i,x] ∧ Derivable bs cap [i,flipNum x] := by
 rcases List.mem_cons.mp hi with rfl|hi
 · exact ⟨hrx,derive_reorder hxr (by intro j;simp[or_comm])⟩
 · obtain ⟨hri,hir⟩:=cycle_paths r i xs hi hbase hpos
   have h1:=implication_compose hir hrx (Ne.symm (hpos i (by simp[hi]) r (by simp))) (hpx r (by simp)).1
   have h2:=implication_compose hxr hri (Ne.symm (hpx r (by simp)).2) (hpos r (by simp) i (by simp[hi]))
   exact ⟨h1,derive_reorder h2 (by intro j;simp[or_comm])⟩

#print axioms pathLast_append
#print axioms pathEdges_append
#print axioms pathLast_single
#print axioms split_member
#print axioms cycle_paths
#print axioms representative_substitution
end
end ATG.G2084
