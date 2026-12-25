import PaperIIPCMPermitNormalForm
import PaperIIPCMFlagBitsFull
import PaperIIPCMFlagsExact
set_option maxHeartbeats 1000000

/-! Exact reusable finite-table interface for the native permit.
The only new compilation premise is a single parameter-preserving table
constructor, not a permit oracle. All displayed aggregation/readout gates
are already genuine unrestricted native representatives. -/
namespace ATG.PaperII.PCMPermitTableAlgebra
open PaperI.Native PCMKernelClosure PCMRecordFields ConePack
open PCMClockIndexed PCMRecordLocal PCMRecordHeadStep PCMRecordLengthOrder

def paramTable (f:Word→Word) (w:Word):Word :=
  encode ((List.range ((left w).length+1)).map fun i=>
    f (pairRaw (List.replicate i true) (right w)))

def PTable : Prop := ∀ f,WRep f→WRep (paramTable f)

def tableOf (f:Word→Word) (cap ctx:Word→Word) (w:Word):Word :=
  paramTable f (pairRaw (cap w) (ctx w))

theorem tableOf_rep (K:PTable) (f cap ctx:Word→Word)
    (hf:WRep f)(hc:WRep cap)(hx:WRep ctx):WRep (tableOf f cap ctx) :=
  PCMWordCompFull.wordComp (paramTable f) (fun w=>pairRaw (cap w) (ctx w)) (K f hf) (PCMPairFull.pair _ _ hc hx)

theorem tableOf_exact (f cap ctx:Word→Word) (w:Word):
    tableOf f cap ctx w=encode ((List.range ((cap w).length+1)).map fun i=>
         f (pairRaw (List.replicate i true) (ctx w))) := by simp [tableOf,paramTable,left_pair,right_pair]

def boolTable (f:Word→Bool) (cap ctx:Word→Word) (w:Word):Word :=
  tableOf (fun x=>asBit (f x)) cap ctx w

theorem boolTable_rep (K:PTable) (f:Word→Bool)(cap ctx:Word→Word)
    (hf:BRep f)(hc:WRep cap)(hx:WRep ctx):WRep (boolTable f cap ctx) :=
  tableOf_rep K _ _ _ (PCMBoolWordFull.boolWord _ hf) hc hx

theorem boolTable_exact (f:Word→Bool)(cap ctx:Word→Word)(w:Word):
    boolTable f cap ctx w=encode ((List.range ((cap w).length+1)).map fun i=>
      [f (pairRaw (List.replicate i true) (ctx w))]) := by simp [boolTable,asBit,tableOf_exact]

def anyOf (f:Word→Bool)(cap ctx:Word→Word)(w:Word):Bool:=
  PCMFlagsFull.anyTrue (boolTable f cap ctx w)
def allOf (f:Word→Bool)(cap ctx:Word→Word)(w:Word):Bool:=
  PCMFlagsFull.allTrue (boolTable f cap ctx w)
def countOf (f:Word→Bool)(cap ctx:Word→Word)(w:Word):Word:=
  PCMFlagsFull.tally (boolTable f cap ctx w)
def maskOf (f:Word→Bool)(cap ctx:Word→Word)(w:Word):Word:=
  PCMFlagBitsFull.tally (boolTable f cap ctx w)

theorem anyOf_rep (K:PTable)(f:Word→Bool)(cap ctx:Word→Word)
    (hf:BRep f)(hc:WRep cap)(hx:WRep ctx):BRep (anyOf f cap ctx) :=
  PCMBooleanComp.boolComp PCMFlagsFull.anyTrue (boolTable f cap ctx) PCMFlagsFull.any_rep (boolTable_rep K _ _ _ hf hc hx)
theorem allOf_rep (K:PTable)(f:Word→Bool)(cap ctx:Word→Word)
    (hf:BRep f)(hc:WRep cap)(hx:WRep ctx):BRep (allOf f cap ctx) :=
  PCMBooleanComp.boolComp PCMFlagsFull.allTrue (boolTable f cap ctx) PCMFlagsFull.all_rep (boolTable_rep K _ _ _ hf hc hx)
theorem countOf_rep (K:PTable)(f:Word→Bool)(cap ctx:Word→Word)
    (hf:BRep f)(hc:WRep cap)(hx:WRep ctx):WRep (countOf f cap ctx) :=
  PCMWordCompFull.wordComp PCMFlagsFull.tally (boolTable f cap ctx) PCMFlagsFull.count_rep (boolTable_rep K _ _ _ hf hc hx)
theorem maskOf_rep (K:PTable)(f:Word→Bool)(cap ctx:Word→Word)
    (hf:BRep f)(hc:WRep cap)(hx:WRep ctx):WRep (maskOf f cap ctx) :=
  PCMWordCompFull.wordComp PCMFlagBitsFull.tally (boolTable f cap ctx) PCMFlagBitsFull.count_rep (boolTable_rep K _ _ _ hf hc hx)

theorem anyOf_exact (f:Word→Bool)(cap ctx:Word→Word)(w:Word):
    anyOf f cap ctx w=true ↔ ∃ i≤(cap w).length,
      f (pairRaw (List.replicate i true) (ctx w))=true :=by
  rw [anyOf,boolTable_exact,PCMFlagsExact.any_encoded]
  simp only [List.mem_map,List.mem_range,List.cons.injEq,and_true]
  constructor <;> rintro ⟨i,hi,h⟩ <;> exact ⟨i,by omega,h⟩

theorem allOf_exact (f:Word→Bool)(cap ctx:Word→Word)(w:Word):
    allOf f cap ctx w=true ↔ ∀ i≤(cap w).length,
      f (pairRaw (List.replicate i true) (ctx w))=true :=by
  rw [allOf,boolTable_exact,PCMFlagsExact.all_encoded]
  simp only [List.mem_map,List.mem_range,List.cons.injEq,and_true]
  constructor
  · intro h i hi
    simpa using h _ ⟨i,by omega,rfl⟩
  · intro h a ha
    obtain ⟨i,hi,rfl⟩:=ha
    simpa using h i (by omega)

theorem countOf_exact (f:Word→Bool)(cap ctx:Word→Word)(w:Word):
    countOf f cap ctx w=
      List.replicate (((List.range ((cap w).length+1)).filter fun i=>
        f (pairRaw (List.replicate i true) (ctx w))).length) true :=by
  rw [countOf,boolTable_exact,PCMFlagsFull.tally_encoded,PCMFlagsFull.countTrue,
    List.filter_map,List.length_map]
  have h : ((fun w : Word => w == [true]) ∘ fun i=>[f (pairRaw (List.replicate i true) (ctx w))]) =
      (fun i=>f (pairRaw (List.replicate i true) (ctx w))) := by
    funext i
    cases hi:f (pairRaw (List.replicate i true) (ctx w)) <;> simp [hi,Function.comp_def]
  rw [h]

theorem maskOf_exact (f:Word→Bool)(cap ctx:Word→Word)(w:Word):
    maskOf f cap ctx w=(List.range ((cap w).length+1)).map fun i=>
      f (pairRaw (List.replicate i true) (ctx w)) :=by
  rw [maskOf,boolTable_exact]
  simpa [List.map_map,Function.comp_def] using
    PCMFlagBitsFull.exact_singleton ((List.range ((cap w).length+1)).map fun i=>f (pairRaw (List.replicate i true) (ctx w)))

#print axioms tableOf_rep
#print axioms tableOf_exact
#print axioms boolTable_rep
#print axioms boolTable_exact
#print axioms anyOf_rep
#print axioms allOf_rep
#print axioms countOf_rep
#print axioms maskOf_rep
#print axioms anyOf_exact
#print axioms allOf_exact
#print axioms countOf_exact
#print axioms maskOf_exact
end ATG.PaperII.PCMPermitTableAlgebra
