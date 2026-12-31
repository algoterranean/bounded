import NativeERSound2537
namespace ATG.R3477
open NativeERSound2537

theorem same_membership {a b:Clause}(h:∀x,x∈a↔x∈b):same a b=true:=by
 apply Bool.and_eq_true_iff.mpr
 constructor
 · apply List.all_eq_true.mpr
   intro x hx;exact List.contains_iff_mem.mpr ((h x).mp hx)
 · apply List.all_eq_true.mpr
   intro x hx;exact List.contains_iff_mem.mpr ((h x).mpr hx)

-- Guard duplication from the two parents is only a set duplicate, and
-- exact native resolution admits the normalized guarded resolvent.
theorem guarded_resolution (D A B:Clause)(p:Lit)(h1:p∉D)(h2:flip p∉D):
 same (resolve (D++A) (D++B) p) (D++resolve A B p)=true:=by
 apply same_membership
 intro x
 simp only [resolve,List.mem_append,List.mem_filter,ne_eq,bne_iff_ne]
 constructor
 · rintro (⟨h|h,hn⟩|⟨h|h,hn⟩)
   · exact Or.inl h
   · exact Or.inr (Or.inl ⟨h,hn⟩)
   · exact Or.inl h
   · exact Or.inr (Or.inr ⟨h,hn⟩)
 · rintro (h|⟨h,hn⟩|⟨h,hn⟩)
   · exact Or.inl ⟨Or.inl h,fun he=>h1 (he ▸ h)⟩
   · exact Or.inl ⟨Or.inr h,hn⟩
   · exact Or.inr ⟨Or.inr h,hn⟩

-- Actual guarded unit elimination: a negative body literal p is
-- deleted by the previously derived positive unit flip p.
theorem guarded_unit (D A:Clause)(p:Lit)(h1:p∉D)(h2:flip p∉D):
 same (resolve (D++A) (D++[flip p]) p) (D++A.filter (· != p))=true:=by
 apply same_membership
 intro x
 simp only [resolve,List.mem_append,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,ne_eq,bne_iff_ne]
 constructor
 · rintro (⟨h|h,hn⟩|⟨h|he,hn⟩)
   · exact Or.inl h
   · exact Or.inr ⟨h,hn⟩
   · exact Or.inl h
   · exact False.elim (hn he)
 · rintro (h|⟨h,hn⟩)
   · exact Or.inl ⟨Or.inl h,fun he=>h1 (he ▸ h)⟩
   · exact Or.inl ⟨Or.inr h,hn⟩

-- Two opposite exact branch blockers eliminate their one last variable.
theorem blocker_merge (D:Clause)(p:Lit)(h1:p∉D)(h2:flip p∉D):
 same (resolve (D++[p]) (D++[flip p]) p) D=true:=by
 have hu:=guarded_unit D [p] p h1 h2
 simpa using hu

-- Deletion-Horn use: original unsatisfied guard literals are a subset
-- of the branch blocker; weakening to the blocker+residual is valid.
theorem blocker_weaken (C D:Clause)(guard:Lit→Bool)
 (h:∀p∈C,guard p=true→p∈D):
 subset C (D++ C.filter (fun p=> !(guard p)))=true:=by
 apply List.all_eq_true.mpr
 intro p hp
 apply List.contains_iff_mem.mpr
 by_cases hg:guard p=true
 · exact List.mem_append_left _ (h p hp hg)
 · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hp,by simp [hg]⟩)

-- Exact finite candidate search stage cost. The solver externally
-- enumerates all program words of length at most ell and clocks them
-- through 2^ell. This bound counts all simulations, not nominal savings.
theorem stage_cost (ell:Nat): (2^ell+2^ell)*2^ell=2^(2*ell+1):=by
 rw [←Nat.two_mul, Nat.mul_assoc,←Nat.pow_add, Nat.mul_comm 2,←Nat.pow_succ]
 congr 1;omega

#print axioms guarded_resolution
#print axioms guarded_unit
#print axioms blocker_merge
#print axioms blocker_weaken
#print axioms stage_cost
end ATG.R3477
