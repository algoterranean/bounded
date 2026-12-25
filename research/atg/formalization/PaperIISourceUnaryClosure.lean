import PaperIISourceEnumeration
/-! Actual unary zero, one, length and predecessor closure in the
covered source hull. Numeric results are literal unary representations. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceUnaryClosure
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer ATG.PaperII.SourceModel
open ATG.PaperII.SourceOutputTransform ATG.PaperII.SourceOutputRoutine
open ATG.PaperII.SourceMarkerClosure ATG.PaperII.SourceEnumeration
open ATG.PaperII ATG.PaperII.SaturatedSourceHull ATG.PaperII.LiteralVPVSourceHull
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVNamed ATG.GrammarVPVFormation
abbrev Bits := PaperI.Native.Bits

def lengthFilter : Filter where
  r:=1
  next:=fun p _=>p
  emit:=fun _ a=>if a=0 then 0 else 2
  flush:=fun _=>0
  pos:=by decide
  next_lt:=by intros;assumption
  emit_lt:=by intros;split<;>decide
  flush_lt:=by decide
  silent_next:=by intro; rfl
  silent_emit:=by intro; rfl

theorem length_scan (w : Bits) :
    scan lengthFilter w=(0,List.replicate w.length true) := by
  induction w using List.reverseRecOn with
  | nil=>rfl
  | append_singleton w b ih=>
    rw [show w++[b]=w++appendAction .search (if b then 2 else 1) by cases b<;>rfl,
      scan_append _ _ _ (by cases b<;>decide),ih]
    cases b<;>simp [lengthFilter,appendAction,List.replicate_add]

theorem length_finish (w : Bits) : finish lengthFilter w=List.replicate w.length true := by
  rw [finish,length_scan]
  simp [lengthFilter,appendAction]

def lengthRoutine (P : Routine) : Routine := compiled lengthFilter P
theorem length_value (P : Routine) (x : Bits) : value (lengthRoutine P) x=List.replicate (value P x).length true := by
  rw [lengthRoutine,compiled_value,length_finish]

theorem length_rep (U : Large Bits) (g : Nat→Routine) (hg:Covers g) (f:Bits→Bits)
    (hf:Represented U g f) : RepresentedNat U g (fun x=>(f x).length) := by
  obtain ⟨j,hj⟩:=hf
  obtain ⟨k,hk⟩:=hg (lengthRoutine (g j))
  refine ⟨k,U.mono ?_ hj⟩
  intro x hx
  rw [hk,length_value]
  exact congrArg (fun v=>List.replicate v.length true) hx

theorem pd_rep (U : Large Bits) (g : Nat→Routine) (hg:Covers g) (f:Bits→Nat)
    (hf:RepresentedNat U g f) : RepresentedNat U g (fun x=>f x-1) := by
  have h:= (marker_closed U g hg).stripRep _ hf
  apply rep_saturate U g h
  apply U.mono _ U.whole
  intro x _
  change List.replicate (f x-1) true=(List.replicate (f x) true).dropLast
  simp [List.dropLast_eq_take]

theorem zero_closed (U : Large Bits) (g : Nat→Routine) (hg:Covers g) :
    ClosedOp U g (realizeCode Code.zero) := by
  intro r hr
  exact represented_empty U g hg

theorem one_closed (U : Large Bits) (g : Nat→Routine) (hg:Covers g) :
    ClosedOp U g (realizeCode Code.one) := by
  intro r hr
  have h:=covers_rep U g hg (markRoutine emptyRoutine)
  apply rep_saturate U g h
  apply U.mono _ U.whole
  intro x _
  change [true]=value (markRoutine emptyRoutine) x
  rw [mark_value,empty_value]
  rfl

theorem len_closed (U : Large Bits) (g : Nat→Routine) (hg:Covers g) :
    ClosedOp U g (realizeCode Code.len) := by
  intro r hr
  exact length_rep U g hg _ (hr 0)

theorem pred_closed (U : Large Bits) (g : Nat→Routine) (hg:Covers g) :
    ClosedOp U g (realizeCode Code.pd) := by
  intro r hr
  exact pd_rep U g hg _ (hr 0)

#print axioms length_scan
#print axioms length_finish
#print axioms length_value
#print axioms length_rep
#print axioms pd_rep
#print axioms zero_closed
#print axioms one_closed
#print axioms len_closed
#print axioms pred_closed
end ATG.PaperII.SourceUnaryClosure
