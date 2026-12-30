import Demand2644
namespace ATG.G2652
open ATG.G2636 ATG.G2644
variable {X U Z : Type}

/-- Reuse the same, not necessarily known, D witness on every true C-side
universal proposal. Else supply canonical actual C-side rejection or dummy.
The run is defined even for inconsistent/invalid guessed witness bits. -/
def reuse (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U) (z : Z) :
    Nat→List (Reply U Z)→Option Z
  | 0,_ => none
  | q+1,h => match S h with
    | .ex x u w => if successB c W (.ex x u w) then some w
                   else reuse S c W dummy Us z q (h++[dummy])
    | .univ x => match firstC c x Us with
        | none => reuse S c W dummy Us z q (h++[(dummy.1,z)])
        | some u => reuse S c W dummy Us z q (h++[(u,dummy.2)])

theorem reuse_verified (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U)
    (z : Z) (q : Nat) (h : List (Reply U Z)) (w : Z)
    (e : reuse S c W dummy Us z q h = some w) : W w=true := by
  induction q generalizing h with
  | zero => simp [reuse] at e
  | succ q ih =>
    simp only [reuse] at e
    cases hs : S h with
    | ex x u a =>
      simp only [hs] at e
      by_cases ht : successB c W (.ex x u a)=true
      · rw [if_pos ht] at e
        cases e
        exact ((successB_exact c W _).mp ht).2
      · rw [if_neg ht] at e
        exact ih _ e
    | univ x =>
      simp only [hs] at e
      cases he : firstC c x Us <;> simp only [he] at e <;> exact ih _ e

theorem reuse_legal_exhaust (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U)
    (z : Z) (hz : W z=true) (q : Nat) (h : List (Reply U Z))
    (hl : Legal S c W h) (e : reuse S c W dummy Us z q h = none) :
    ∃ h', Legal S c W h' ∧ h'.length=h.length+q := by
  induction q generalizing h with
  | zero => exact ⟨h,hl,by simp⟩
  | succ q ih =>
    simp only [reuse] at e
    cases hs : S h with
    | ex x u a =>
      simp only [hs] at e
      by_cases ht : successB c W (.ex x u a)=true
      · rw [if_pos ht] at e; contradiction
      · rw [if_neg ht] at e
        have hr : refutes c W (S h) dummy := by
          rw [hs]
          intro hh
          exact ht ((successB_exact c W _).mpr hh)
        obtain ⟨h',hl',he⟩:=ih (h++[dummy]) (.step hl hr) e
        exact ⟨h',hl',by simp at he; omega⟩
    | univ x =>
      simp only [hs] at e
      cases he : firstC c x Us with
      | none =>
        simp only [he] at e
        have hr : refutes c W (S h) (dummy.1,z) := by rw [hs]; exact Or.inr hz
        obtain ⟨h',hl',he⟩:=ih (h++[(dummy.1,z)]) (.step hl hr) e
        exact ⟨h',hl',by simp at he; omega⟩
      | some u =>
        simp only [he] at e
        have hr : refutes c W (S h) (u,dummy.2) := by
          rw [hs]; exact Or.inl (firstC_some c x Us u he).2
        obtain ⟨h',hl',he⟩:=ih (h++[(u,dummy.2)]) (.step hl hr) e
        exact ⟨h',hl',by simp at he; omega⟩

theorem valid_reuse_finds (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U)
    (z : Z) (hz : W z=true) (q : Nat)
    (wins : ∀ h,Legal S c W h→h.length<q) :
    ∃ w,reuse S c W dummy Us z q []=some w ∧ W w=true := by
  cases e : reuse S c W dummy Us z q [] with
  | none =>
    obtain ⟨h,hl,he⟩ := reuse_legal_exhaust S c W dummy Us z hz q [] .nil e
    have hlt := wins h hl
    simp at he
    omega
  | some w => exact ⟨w,rfl,reuse_verified S c W dummy Us z q [] w e⟩

#print axioms reuse_verified
#print axioms reuse_legal_exhaust
#print axioms valid_reuse_finds

/-- Finite adaptive binary interaction with a single fixed but unknown witness.
A query can be a literal input bit, or a paid row/history-dependent function.
Only its answer is guessed; no need to find a witness realizing a guessed
sequence. Outcomes are independently verified by W. -/
inductive QueryTree (Z : Type) where
  | leaf (answer : Option Z)
  | ask (query : Z→Bool) (no yes : QueryTree Z)

def QueryTree.trace : QueryTree Z→Z→Nat→Option Z
  | .leaf a,_,_ => a
  | .ask _ _ _,_,0 => none
  | .ask f l r,z,k+1 => if f z then r.trace z k else l.trace z k

def QueryTree.outputs : QueryTree Z→Nat→List Z
  | .leaf none,_ => []
  | .leaf (some z),_ => [z]
  | .ask _ _ _,0 => []
  | .ask _ l r,k+1 => l.outputs k ++ r.outputs k

theorem trace_mem (tree : QueryTree Z) (z w : Z) (k : Nat)
    (e : tree.trace z k=some w) : w∈tree.outputs k := by
  induction tree generalizing k with
  | leaf a =>
    cases a with
    | none => simp [QueryTree.trace] at e
    | some a => simp [QueryTree.trace] at e; simp [QueryTree.outputs,e]
  | ask f l r il ir =>
    cases k with
    | zero => simp [QueryTree.trace] at e
    | succ k =>
      by_cases hf:f z=true
      · exact List.mem_append_right _ (ir k (by simpa [QueryTree.trace,hf] using e))
      · exact List.mem_append_left _ (il k (by simpa [QueryTree.trace,hf] using e))

theorem outputs_bound (tree : QueryTree Z) (k : Nat) :
    (tree.outputs k).length≤2^k := by
  induction tree generalizing k with
  | leaf a =>
    cases a <;> simp [QueryTree.outputs,Nat.one_le_two_pow]
  | ask f l r il ir =>
    cases k with
    | zero => simp [QueryTree.outputs]
    | succ k =>
      simp only [QueryTree.outputs,List.length_append,Nat.pow_succ]
      have hl:=il k
      have hr:=ir k
      omega

def querySolve (W : Z→Bool) (tree : QueryTree Z) (k : Nat) : Bool :=
  (tree.outputs k).any W

theorem querySolve_sound (W : Z→Bool) (tree : QueryTree Z) (k : Nat)
    (h : querySolve W tree k=true) : ∃ w,W w=true := by
  obtain ⟨w,_,hw⟩:=List.any_eq_true.mp h
  exact ⟨w,hw⟩

theorem querySolve_complete (W : Z→Bool) (tree : QueryTree Z)
    (z w : Z) (k : Nat) (h : tree.trace z k=some w) (hw : W w=true) :
    querySolve W tree k=true :=
  List.any_eq_true.mpr ⟨w,trace_mem tree z w k h,hw⟩

/-- Only ONE accepting genuine-witness replay needs to be within k observations.
There is no assumption on the correctness of guessed inconsistent transcripts. -/
theorem actual_query_decides (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U)
    (q k : Nat) (tree : QueryTree Z)
    (wins : ∀ h,Legal S c W h→h.length<q)
    (bounded : (∃ z,W z=true)→∃ z,W z=true ∧
      tree.trace z k=reuse S c W dummy Us z q []) :
    querySolve W tree k=true ↔ ∃ z,W z=true := by
  constructor
  · exact querySolve_sound W tree k
  · intro hz
    obtain ⟨z,hz,he⟩:=bounded hz
    obtain ⟨w,hw,hW⟩:=valid_reuse_finds S c W dummy Us z hz q wins
    exact querySolve_complete W tree z w k (he.trans hw) hW

#print axioms trace_mem
#print axioms outputs_bound
#print axioms querySolve_sound
#print axioms querySolve_complete
#print axioms actual_query_decides
end ATG.G2652
