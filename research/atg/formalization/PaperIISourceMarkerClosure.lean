import PaperIISourceOutputRoutine
import PaperIIFormedVerifierName
/-! For genuinely native bounded routines the actual ordinary output
marker and drop-last operations compile with one more real terminal
step. This removes separate marker hypotheses once the source
enumeration covers every native Routine. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceMarkerClosure
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer ATG.PaperII.SourceModel
open ATG.PaperII.SourceOutputTransform ATG.PaperII.SourceOutputRoutine
open ATG.PaperII ATG.PaperII.SaturatedSourceHull ATG.PaperII.MarkedTypedBridge
abbrev Bits := PaperI.Native.Bits

def markFilter : Filter where
  r:=1
  next:=fun p _=>p
  emit:=fun _ a=>a
  flush:=fun _=>2
  pos:=by decide
  next_lt:=by intros;assumption
  emit_lt:=by intros;assumption
  flush_lt:=by decide
  silent_next:=by intro; rfl
  silent_emit:=by intro; rfl

def stripFilter : Filter where
  r:=3
  next:=fun p a=>if a=0 then p else a
  emit:=fun p a=>if a=0 then 0 else p
  flush:=fun _=>0
  pos:=by decide
  next_lt:=by intro p a hp ha;split<;>assumption
  emit_lt:=by intro p a hp ha;split<;>omega
  flush_lt:=by decide
  silent_next:=by intro; rfl
  silent_emit:=by intro; rfl

theorem mark_acc (w : Bits) : scan markFilter w=(0,w) := by
  induction w using List.reverseRecOn with
  | nil=>rfl
  | append_singleton w b ih=>
    rw [show w++[b]=w++appendAction .search (if b then 2 else 1) by cases b<;>rfl,
      scan_append _ _ _ (by cases b<;>decide),ih]
    cases b<;>rfl

theorem mark_finish (w : Bits) : finish markFilter w=mark w := by
  rw [finish,mark_acc]
  rfl

theorem strip_acc (w : Bits) :
    scan stripFilter w=(if w=[] then 0 else if w.getLastD false then 2 else 1,w.dropLast) := by
  induction w using List.reverseRecOn with
  | nil=>rfl
  | append_singleton w b ih=>
    rw [show w++[b]=w++appendAction .search (if b then 2 else 1) by cases b<;>rfl,
      scan_append _ _ _ (by cases b<;>decide),ih]
    by_cases h0:w=[]
    · subst w
      cases b<;>rfl
    · have h:w.dropLast++[w.getLastD false]=w:=by
        rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast h0,Option.getD_some,List.dropLast_concat_getLast]
      have he:(w++[b]).getLastD false=b:=by simp
      have hd:(w++[b]).dropLast=w:=by simp
      have hn:w++[b]≠[]:=by simp
      have ha:appendAction .search (if b then 2 else 1)=[b]:=by cases b<;>rfl
      rw [ha,he,hd,if_neg hn,if_neg h0]
      cases b <;> cases hb:w.getLastD false <;>
        rw [hb] at h <;> simp [stripFilter,appendAction,hb,h]

theorem strip_finish (w : Bits) : finish stripFilter w=w.dropLast := by
  rw [finish,strip_acc]
  simp [stripFilter,appendAction]

def markRoutine (P : Routine) : Routine := compiled markFilter P
def stripRoutine (P : Routine) : Routine := compiled stripFilter P

theorem mark_value (P : Routine) (x : Bits) : value (markRoutine P) x=mark (value P x) := by
  rw [markRoutine,compiled_value,mark_finish]

theorem strip_value (P : Routine) (x : Bits) : value (stripRoutine P) x=(value P x).dropLast := by
  rw [stripRoutine,compiled_value,strip_finish]

/-- Every actual native Routine output is included, as in the ordinary
full native source class. This is an explicit coverage premise, not
a claim that every arbitrary semantic function is computable. -/
def Covers (g : Nat→Routine) : Prop := ∀ P : Routine,∃ j,∀ x,value (g j) x=value P x

theorem marker_closed (U : Large Bits) (g : Nat→Routine) (hg:Covers g) : MarkerClosed U g := by
  constructor
  · intro f hf
    obtain ⟨j,hj⟩:=hf
    obtain ⟨k,hk⟩:=hg (markRoutine (g j))
    refine ⟨k,U.mono ?_ hj⟩
    intro x hx
    rw [hk,mark_value]; exact congrArg mark hx
  · intro f hf
    obtain ⟨j,hj⟩:=hf
    obtain ⟨k,hk⟩:=hg (stripRoutine (g j))
    refine ⟨k,U.mono ?_ hj⟩
    intro x hx
    rw [hk,strip_value]; exact congrArg List.dropLast hx

theorem covers_rep (U : Large Bits) (g : Nat→Routine) (hg:Covers g) (P:Routine) :
    Represented U g (value P) := by
  obtain ⟨j,hj⟩:=hg P
  exact ⟨j,U.mono (fun x _=>(hj x).symm) U.whole⟩

theorem covered_pair (U : Large Bits) (g h : Nat→Routine) (hg:Covers g) (hh:Covers h) :
    (∀ j,Represented U g (value (h j))) ∧ (∀ j,Represented U h (value (g j))) :=
  ⟨fun j=>covers_rep U g hg (h j),fun j=>covers_rep U h hh (g j)⟩

#print axioms mark_acc
#print axioms mark_finish
#print axioms strip_acc
#print axioms strip_finish
#print axioms mark_value
#print axioms strip_value
#print axioms marker_closed
#print axioms covers_rep
#print axioms covered_pair
end ATG.PaperII.SourceMarkerClosure
