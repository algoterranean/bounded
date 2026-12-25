import PaperIVLocal1077Cycles

/-! Exact leaf and branch attachments for PI987. A supplied parent-before-child
ordering is the only graph-theoretic premise here. The actual row witnesses
are constructed, not supplied. -/
namespace ATG.PaperIVLocal1077
open ATG.BilinearPath (Line)
variable {K : Type*} [Field K]

theorem unary_row (a b : K) :
    ∃ x : Line K, a*x.u+b*x.v=0 := by
  by_cases ha : a=0
  · exact ⟨⟨1,0,Or.inl one_ne_zero⟩,by simp [ha]⟩
  · exact ⟨⟨-b,a,Or.inr ha⟩,by dsimp; ring⟩

inductive Attachment (K : Type*)
  | free
  | unary (a b : K)
  | binary (parent : Nat) (m : Mat K)

def AttachValid (n : Nat) : Attachment K → Prop
  | .binary i _ => i<n
  | _ => True

def AllAttachValid (n : Nat) : List (Attachment K) → Prop
  | [] => True
  | a::as => AttachValid n a ∧ AllAttachValid (n+1) as

def Attached (old : List (Line K)) (x : Line K) : Attachment K → Prop
  | .free => True
  | .unary a b => a*x.u+b*x.v=0
  | .binary i m => ∃ p, old[i]?=some p ∧ row m p x

theorem attachOne (old : List (Line K)) (a : Attachment K)
    (h : AttachValid old.length a) : ∃ x : Line K, Attached old x a := by
  cases a with
  | free => exact ⟨⟨1,0,Or.inl one_ne_zero⟩,trivial⟩
  | unary a b => exact unary_row a b
  | binary i m =>
    have hi : i<old.length := h
    let p := old[i]'hi
    obtain ⟨x,hx⟩ := extend_row m p
    exact ⟨x,p,(List.getElem?_eq_getElem hi),hx⟩

def AttachmentRun : List (Line K) → List (Attachment K) → List (Line K) → Prop
  | old,[],out => out=old
  | old,a::as,out => ∃ x, Attached old x a ∧ AttachmentRun (old++[x]) as out

/-- For a supplied legal attachment order, simultaneously satisfy all unary
and binary rows while retaining the already assigned exact anchors. -/
theorem all_attachments (as : List (Attachment K)) (old : List (Line K))
    (h : AllAttachValid old.length as) : ∃ out, AttachmentRun old as out := by
  induction as generalizing old with
  | nil => exact ⟨old,rfl⟩
  | cons a as ih =>
    obtain ⟨x,hx⟩ := attachOne old a h.1
    have hh : AllAttachValid (old++[x]).length as := by simpa using h.2
    obtain ⟨out,ho⟩ := ih (old++[x]) hh
    exact ⟨out,x,hx,ho⟩

/-- Every generated list really extends the original assignments. -/
theorem attachments_keep (as : List (Attachment K)) (old out : List (Line K))
    (h : AttachmentRun old as out) : ∃ tail, out=old++tail ∧ tail.length=as.length := by
  induction as generalizing old with
  | nil =>
    exact ⟨[],by simpa [AttachmentRun] using h, rfl⟩
  | cons a as ih =>
    obtain ⟨x,_,ho⟩ := h
    obtain ⟨ys,hy,hl⟩ := ih (old++[x]) ho
    exact ⟨x::ys,by simpa [List.append_assoc] using hy,by simp [hl]⟩

#print axioms unary_row
#print axioms attachOne
#print axioms all_attachments
#print axioms attachments_keep
end ATG.PaperIVLocal1077
