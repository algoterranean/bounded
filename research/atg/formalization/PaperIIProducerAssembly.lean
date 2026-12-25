import PaperIIProducerBasic
/-! Actual ordinary certificate assembly above the fixed literal
single-routine certified trace producer. The formerly unbounded member
list is built by the now-proved unrestricted table compiler. All
remaining record assembly uses existing genuine native pair/marker,
projection, fixed emitter and composition closures. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.ProducerAssembly
open PaperI.Native PCMKernelClosure PCMEnum PCMPayload PCMCheckerWord
open ConePack (encode)
open PCMWordCompFull (wordComp)
open PCMPairFull (pair)

theorem pair_marked_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g):
    WRep (fun x=>RawParser.pairEncode (f x) (g x)) := by
  have h:=wordComp mark _ PCMMarker.marker_rep (pair f g hf hg)
  simpa only [mark_pairRaw] using h

theorem finite_list_rep (fs:List (Word→Word)) (h:∀ f∈fs,WRep f) :
    WRep (fun x=>encode (fs.map (fun f=>f x))) := by
  induction fs with
  | nil=>exact ProducerBasic.const_rep [true]
  | cons f fs ih=>
    have hf:=h f (by simp)
    have hg:=ih (fun g hg=>h g (by simp [hg]))
    exact pair_marked_rep f _ hf hg

def certFunction (k:Kind) (r:Routine):Word→Word :=
  fun F=>encodeCert (PCMPayload.produce k r.code F r.degree)
def FixedCert : Prop:=∀ k r,WRep (certFunction k r)

def mword (x:Word):Word:=List.replicate (left x).length true
def Fword (x:Word):Word:=left (strip (right x))
def baseword (x:Word):Word:=right (strip (right x))
def unaryMarked (x:Word):Word:=mark (mword x)

theorem mword_rep:WRep mword:=wordComp (fun X=>List.replicate X.length true) left ProducerBasic.unary_rep PCMLeft.left_rep
theorem Fword_rep:WRep Fword:=
  wordComp left _ PCMLeft.left_rep (wordComp strip right PCMStrip.strip_rep PCMRight.right_rep)
theorem baseword_rep:WRep baseword:=
  wordComp right _ PCMRight.right_rep (wordComp strip right PCMStrip.strip_rep PCMRight.right_rep)
theorem unaryMarked_rep:WRep unaryMarked:=wordComp mark mword PCMMarker.marker_rep mword_rep

theorem query_rep : WRep (fun x=>PCMChecker.queryInput (left x).length (Fword x) (baseword x)) := by
  exact pair_marked_rep mword _ mword_rep (pair_marked_rep Fword baseword Fword_rep baseword_rep)

def memberFunction (r:Nat):Word→Word :=
  fun u=>encodeCert (decisionProduce (specAt r).1 (mark u))
theorem memberFunction_rep (r:Nat) (h:WRep (certFunction .decision (specAt r).1)) :
    WRep (memberFunction r):=
  wordComp (certFunction .decision (specAt r).1) mark h PCMMarker.marker_rep
theorem memberList_rep (r:Nat) (h:WRep (certFunction .decision (specAt r).1)) :
    WRep (fun x=>encode ((members r 0 ((left x).length+1)).map encodeCert)) := by
  have ht:=PCMTablesNativeFull.table (memberFunction r) (memberFunction_rep r h)
  have hc:=wordComp _ left ht PCMLeft.left_rep
  have he: (fun x=>encode ((members r 0 ((left x).length+1)).map encodeCert))=
      (fun x=>tabulate (memberFunction r) (left x)):=by
    funext x
    simp [members,tabulate,memberFunction,PCMBatch.unaryInput,List.map_map,Function.comp_def]
  rw [he];exact hc

theorem acceptance_rep (r:Nat) (h:WRep (certFunction .decision (specAt r).2.1)) :
    WRep (fun x=>encodeCert (decisionProduce (specAt r).2.1
      (PCMChecker.queryInput (left x).length (Fword x) (baseword x)))) :=
  wordComp _ _ h query_rep

def failFunction (j:Nat):Word→Word:=
  fun x=>encodeCert (searchProduce (routineAt j) (unaryMarked x))
theorem failureFunction_rep (j:Nat) (h:WRep (certFunction .search (routineAt j))):
    WRep (failFunction j):=wordComp (certFunction .search (routineAt j)) unaryMarked h unaryMarked_rep
theorem failureList_rep (r:Nat) (h:∀ j<r,WRep (certFunction .search (routineAt j))) :
    WRep (fun x=>encode ((failures 0 r (left x).length).map encodeCert)) := by
  let fs:List (Word→Word):=(List.range r).map failFunction
  have hfs:∀ f∈fs,WRep f:=by
    intro f hf
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hf
    exact failureFunction_rep j (h j (List.mem_range.mp hj))
  have he:(fun x=>encode ((failures 0 r (left x).length).map encodeCert))=
      (fun x=>encode (fs.map (fun f=>f x))):=by
    funext x
    simp [failures,fs,failFunction,unaryMarked,mword,PCMBatch.unaryInput,List.map_map,Function.comp_def]
  rw [he]
  exact finite_list_rep fs hfs

theorem produce_fixed (r:Nat)
    (hm:WRep (certFunction .decision (specAt r).1))
    (hq:WRep (certFunction .decision (specAt r).2.1))
    (hf:∀ j<r,WRep (certFunction .search (routineAt j))) :
    WRep (makeKernel r) := by
  let fs:List (Word→Word):=[
    fun _=>List.replicate r true,
    fun x=>encode ((members r 0 ((left x).length+1)).map encodeCert),
    fun x=>encodeCert (decisionProduce (specAt r).2.1
      (PCMChecker.queryInput (left x).length (Fword x) (baseword x))),
    fun x=>encode ((failures 0 r (left x).length).map encodeCert),
    baseword]
  have hfs:∀ f∈fs,WRep f:=by
    intro f hf'
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl|rfl|rfl|rfl|rfl
    · exact ProducerBasic.const_rep _
    · exact memberList_rep r hm
    · exact acceptance_rep r hq
    · exact failureList_rep r hf
    · exact baseword_rep
  have h:=wordComp strip _ PCMStrip.strip_rep (finite_list_rep fs hfs)
  have he:makeKernel r=(fun x=>strip (encode (fs.map (fun f=>f x)))):=by
    funext x
    unfold makeKernel PCMPayload.makeCert PCMPayload.makePayload encodePayload
    rfl
  rw [he]
  exact h

theorem produce (K:FixedCert) : ∀ r,WRep (makeKernel r):=by
  intro r
  exact produce_fixed r (K _ _) (K _ _) (fun j hj=>K _ _)
#print axioms pair_marked_rep
#print axioms finite_list_rep
#print axioms mword_rep
#print axioms Fword_rep
#print axioms baseword_rep
#print axioms unaryMarked_rep
#print axioms query_rep
#print axioms memberFunction_rep
#print axioms memberList_rep
#print axioms acceptance_rep
#print axioms failureFunction_rep
#print axioms failureList_rep
#print axioms produce_fixed
#print axioms produce
end ATG.PaperII.ProducerAssembly
