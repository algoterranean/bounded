import PaperIVBalancedLOC1080
import PaperIVBalancedStandard1079

/-! Executable layout of the actual deduplicated polynomial row list as
three optional monomial slots indexed by a consecutive finite coordinate
set, preserving each row's exact polynomial value. -/
namespace ATG.PaperIVBalanced1080
open PaperIVBalanced1079 PaperIVBalanced1078 PaperIVBalanced1077 SparsePLSPoint
variable {n m : Nat}

local instance coordBEq (R : System (Fin n) m) : BEq (Var R) := ⟨fun a b=>decide (a=b)⟩
local instance coordLawfulBEq (R : System (Fin n) m) : LawfulBEq (Var R) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def coordinateIndex (R : System (Fin n) m) (v : Var R) : Fin (coordinateList R).length :=
  ⟨(coordinateList R).idxOf v,List.idxOf_lt_length_iff.mpr (coordinateList_covers R v)⟩

def coordinateAt (R : System (Fin n) m) (i : Fin (coordinateList R).length) : Var R :=
  (coordinateList R)[i.val]'i.isLt

theorem coordinateIndex_at (R : System (Fin n) m) (i : Fin (coordinateList R).length) :
    coordinateIndex R (coordinateAt R i)=i := by
  apply Fin.ext
  exact (coordinateList_nodup R).idxOf_getElem i.val i.isLt

theorem coordinateAt_index (R : System (Fin n) m) (v : Var R) : coordinateAt R (coordinateIndex R v)=v :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (coordinateList_covers R v))

def indexedPoly {β γ : Type*} (f : β→γ) (p : Polynomial β) (j : Fin 3) :
    Option (γ×γ) := p[j.val]?.map (fun e=>(f e.1,f e.2))

theorem poly_eval3 {β : Type*} (z : β→Bool) (p : Polynomial β) (hp : p.length≤3) :
    eval3 (fun j=>qvalue z (p[j.val]?))=rowEval z p := by
  rcases p with _|⟨a,⟨⟩|⟨b,⟨⟩|⟨c,⟨⟩|⟨d,p⟩⟩⟩⟩
  · rfl
  · rcases a with ⟨a,b⟩
    simp [eval3,qvalue,rowEval,addF_false]
  · rcases a with ⟨a,a'⟩
    rcases b with ⟨b,b'⟩
    simp [eval3,qvalue,rowEval,addF_false]
  · rcases a with ⟨a,a'⟩
    rcases b with ⟨b,b'⟩
    rcases c with ⟨c,c'⟩
    simp [eval3,qvalue,rowEval,addF_false,addF_assoc]
  · simp at hp

theorem indexedPoly_eval (R : System (Fin n) m) (z : Var R→Bool)
    (p : Polynomial (Var R)) (j : Fin 3) :
    qvalue (z∘coordinateAt R) (indexedPoly (coordinateIndex R) p j)=qvalue z (p[j.val]?) := by
  unfold indexedPoly
  cases p[j.val]? with
  | none=>rfl
  | some e=>rcases e with ⟨a,b⟩; simp [qvalue,coordinateAt_index,Function.comp_def]

def packedSystem (R : System (Fin n) m) :
    System (Fin (coordinateList R).length) (PaperIVBalanced1078.canonicalRows R).length :=
  fun i j=>indexedPoly (coordinateIndex R) ((PaperIVBalanced1078.canonicalRows R)[i.val]'i.isLt) j

theorem packed_row (R : System (Fin n) m) (hs : ∀ r,(supportList R r).length≤3)
    (z : Var R→Bool) (r : Fin (PaperIVBalanced1078.canonicalRows R).length) :
    srcValue (packedSystem R) (z∘coordinateAt R) r=
      rowEval z ((PaperIVBalanced1078.canonicalRows R)[r.val]'r.isLt) := by
  unfold srcValue packedSystem
  simp only [indexedPoly_eval]
  apply poly_eval3
  exact ((canonical_sparsity R hs).2 _ (List.getElem_mem r.isLt)).1

theorem packed_literal_point (R : System (Fin n) m) (hs : ∀ r,(supportList R r).length≤3)
    (z : Var R→Bool) :
    LiteralPoint (PaperIVBalanced1078.canonicalRows R) z ↔
      SourcePoint (packedSystem R) (z∘coordinateAt R) := by
  constructor
  · intro h
    refine ⟨fun r=> (packed_row R hs z r).trans (h.1 _ (List.getElem_mem r.isLt)),?_⟩
    obtain ⟨v,hv⟩:=h.2
    exact ⟨coordinateIndex R v,by change z (coordinateAt R (coordinateIndex R v))=true; rwa [coordinateAt_index]⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hp
      rw [←he,←packed_row R hs z ⟨i,hi⟩]
      exact h.1 _
    · obtain ⟨i,hi⟩:=h.2
      exact ⟨coordinateAt R i,hi⟩

def LOC.packed {n k l w : Nat} (L : LOC n k l w) := packedSystem L.system

theorem loc_packed_lift {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool)
    (hs : L.optimal s) :
    ∃ z : Fin (coordinateList L.system).length→Bool,SourcePoint L.packed z := by
  obtain ⟨v,hv,_⟩:=loc_indexed_extension L s hs
  have hp:=pull_literal L.system (List.finRange _) (rootList _) (copies L.system) v hv
  have hsupport:=gate_support (indexedRows L.program L.candidate L.candidateCost L.currentCost)
  exact ⟨PaperIVBalanced1078.pull v∘coordinateAt L.system,
    (packed_literal_point L.system hsupport _).mp hp⟩

end ATG.PaperIVBalanced1080
