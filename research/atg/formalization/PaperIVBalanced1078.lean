import PaperIVBalancedUnique1077

/-! Deduplicated literal occurrence layout. One copy for each genuinely
present (row,variable) pair, rather than six padded slots per row. -/
namespace ATG.PaperIVBalanced1078
open PaperIVBalanced1077 SparsePLSPoint
variable {n m : Nat}

def supportList (R : System (Fin n) m) (r : Fin m) : List (Fin n) :=
  (List.finRange n).filter (fun a => (List.finRange 3).any
    (fun j => match R r j with | none => false | some e => touches a e))

def rawCopies (R : System (Fin n) m) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap (fun r => (supportList R r).map (fun a => (r,a)))

abbrev Copy (R : System (Fin n) m) := {p : Fin m × Fin n // p ∈ rawCopies R}
abbrev Var (R : System (Fin n) m) := Fin n ⊕ Copy R

def copies (R : System (Fin n) m) : List (Copy R) := (rawCopies R).attach

theorem copy_mem_iff (R : System (Fin n) m) (r : Fin m) (a : Fin n) :
    (r,a) ∈ rawCopies R ↔ a ∈ supportList R r := by
  simp [rawCopies,List.mem_flatMap]

theorem support_nodup (R : System (Fin n) m) (r : Fin m) :
    (supportList R r).Nodup :=
  (List.nodup_finRange n).filter _

theorem support_endpoint (R : System (Fin n) m) (r : Fin m) (j : Fin 3)
    (a b : Fin n) (h : R r j=some (a,b)) :
    a ∈ supportList R r ∧ b ∈ supportList R r := by
  constructor
  · simp only [supportList,List.mem_filter,List.mem_finRange,true_and]
    apply List.any_eq_true.mpr
    exact ⟨j,List.mem_finRange j,by simp [h,touches]⟩
  · simp only [supportList,List.mem_filter,List.mem_finRange,true_and]
    apply List.any_eq_true.mpr
    exact ⟨j,List.mem_finRange j,by simp [h,touches]⟩

def lifted (R : System (Fin n) m) (r : Fin m) (j : Fin 3) :
    Option (Var R × Var R) :=
  match h : R r j with
  | none => none
  | some (a,b) => some
      (.inr ⟨(r,a),(copy_mem_iff R r a).mpr (support_endpoint R r j a b h).1⟩,
       .inr ⟨(r,b),(copy_mem_iff R r b).mpr (support_endpoint R r j a b h).2⟩)

def origin {R : System (Fin n) m} : Var R → Fin n
  | .inl a => a
  | .inr c => c.val.2

def pull {R : System (Fin n) m} (x : Fin n→Bool) : Var R→Bool := x ∘ origin
def project {R : System (Fin n) m} (z : Var R→Bool) : Fin n→Bool := fun a=>z (.inl a)

def sourceRow (R : System (Fin n) m) (r : Fin m) : Polynomial (Var R) :=
  (List.finRange 3).filterMap (lifted R r)

theorem pull_term (R : System (Fin n) m) (x : Fin n→Bool) (r : Fin m) (j : Fin 3) :
    qvalue (pull (R:=R) x) (lifted R r j)=qvalue x (R r j) := by
  unfold lifted
  split <;> simp_all [qvalue,pull,origin]

theorem eval_row (R : System (Fin n) m) (z : Var R→Bool) (r : Fin m) :
    rowEval z (sourceRow R r)=eval3 (fun j=>qvalue z (lifted R r j)) := by
  have hl : List.finRange 3=[0,1,2] := by decide
  rw [sourceRow,hl]
  have ht : ([0,1,2] : List (Fin 3)).filterMap (lifted R r)=
      (lifted R r 0).toList++(lifted R r 1).toList++(lifted R r 2).toList := by
    cases h0 : lifted R r 0 <;> cases h1 : lifted R r 1 <;>
      cases h2 : lifted R r 2 <;> simp [h0,h1,h2]
  rw [ht,eval_append,eval_append,eval_option,eval_option,eval_option]
  rfl

theorem pull_row (R : System (Fin n) m) (x : Fin n→Bool) (r : Fin m) :
    rowEval (pull (R:=R) x) (sourceRow R r)=srcValue R x r := by
  rw [eval_row]
  simp only [srcValue,eval3,pull_term]

theorem rawCopies_length (R : System (Fin n) m) :
    (rawCopies R).length=((List.finRange m).map (fun r=>(supportList R r).length)).sum := by
  simp [rawCopies,List.length_flatMap]

theorem copies_nodup (R : System (Fin n) m) : (copies R).Nodup := by
  rw [copies,List.nodup_attach,rawCopies]
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro r hr
    exact (support_nodup R r).map (fun _ _ h=>congrArg Prod.snd h)
  · apply (List.nodup_finRange m).imp
    intro a b hab
    intro q hqa hqb
    obtain ⟨x,hx,h⟩:=List.mem_map.mp hqa
    obtain ⟨y,hy,h'⟩:=List.mem_map.mp hqb
    exact hab (congrArg Prod.fst (h.trans h'.symm))

theorem copies_cover (R : System (Fin n) m) (c : Copy R) : c∈copies R :=
  List.mem_attach _ _

theorem copies_length (R : System (Fin n) m) :
    (copies R).length=((List.finRange m).map (fun r=>(supportList R r).length)).sum := by
  rw [copies,List.length_attach,rawCopies_length]

end ATG.PaperIVBalanced1078
