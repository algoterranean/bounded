import PaperIIPCMClockEndpoints
import PaperIIPCMIndexFull
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMClockIndexed
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack
open PCMClockLocalRecurrence

def fields (L:List (Word→Word)) (w:Word):Word:=encode (L.map fun f=>f w)
theorem fields_rep (L:List (Word→Word)) (h:∀ f∈L,WRep f):WRep (fields L) := by
  induction L with
  | nil=>exact ProducerBasic.const_rep [true]
  | cons f fs ih=>
    have hf:=h f (by simp)
    have hg:=ih (fun g hm=>h g (by simp [hm]))
    have hp:=PCMPairFull.pair _ _ hf hg
    have hh:=PCMWordCompFull.wordComp _ _ PCMMarker.marker_rep hp
    simpa [fields,encode,mark_pairRaw] using hh

/-- Input is [unary base, unary cap, encoded supplied clock rows,
unary queried index]. Selection is genuine input-dependent lookup. -/
def getRow (i:Word→Word) (w:Word):Word:=
  PCMIndexFull.lookup (pairRaw (i w) (nth 2 w))
theorem getRow_rep (i:Word→Word) (hi:WRep i):WRep (getRow i) :=
  PCMWordCompFull.wordComp PCMIndexFull.lookup (fun w=>pairRaw (i w) (nth 2 w)) PCMIndexFull.lookup_rep (PCMPairFull.pair _ _ hi (nth_rep 2))

def queryRow (w:Word):Word:=nth 3 w
def nextRow (w:Word):Word:=queryRow w++[true]
theorem queryRow_rep:WRep queryRow:=nth_rep 3
theorem nextRow_rep:WRep nextRow:=
  ProducerClockFields.append_rep _ _ queryRow_rep (ProducerBasic.const_rep [true])

def makeInput (i j:Word→Word):Word→Word:=fields [nth 0,nth 1,getRow i,getRow j]
theorem makeInput_rep (i j:Word→Word) (hi:WRep i) (hj:WRep j):WRep (makeInput i j):=by
  apply fields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact nth_rep 0
  · exact nth_rep 1
  · exact getRow_rep _ hi
  · exact getRow_rep _ hj

def adjacent (w:Word):Bool:=localCheck (makeInput queryRow nextRow w)
def endpoints (w:Word):Bool:=endpointCheck (makeInput (fun _=>[]) queryRow w)
theorem adjacent_rep:BRep adjacent:=
  PCMBooleanComp.boolComp localCheck _ localCheck_rep (makeInput_rep _ _ queryRow_rep nextRow_rep)
theorem endpoints_rep:BRep endpoints:=
  PCMBooleanComp.boolComp endpointCheck _ endpointCheck_rep
    (makeInput_rep _ _ (ProducerBasic.const_rep []) queryRow_rep)

def supplied (b τ:Nat) (ls:List Word) (i:Nat):Word:=
  encode [List.replicate b true,List.replicate τ true,encode ls,List.replicate i true]

theorem adjacent_input (b τ:Nat) (ls:List Word) (i:Nat):
    makeInput queryRow nextRow (supplied b τ ls i)=
      clockPair b τ (ls.getD i []) (ls.getD (i+1) []) := by
  let w:=supplied b τ ls i
  have h0:nth 0 w=List.replicate b true:=nth_encode _ _ (by simp)
  have h1:nth 1 w=List.replicate τ true:=nth_encode _ _ (by simp)
  have h2:nth 2 w=encode ls:=nth_encode _ _ (by simp)
  have h3:nth 3 w=List.replicate i true:=nth_encode _ _ (by simp)
  simp [makeInput,fields,clockPair,getRow,queryRow,nextRow,h0,h1,h2,h3,w,PCMIndexFull.lookup_encoded,List.getD_eq_getElem?_getD]

theorem endpoint_input (b τ:Nat) (ls:List Word) (d:Nat):
    makeInput (fun _=>[]) queryRow (supplied b τ ls d)=
      clockPair b τ (ls.getD 0 []) (ls.getD d []) := by
  let w:=supplied b τ ls d
  have h0:nth 0 w=List.replicate b true:=nth_encode _ _ (by simp)
  have h1:nth 1 w=List.replicate τ true:=nth_encode _ _ (by simp)
  have h2:nth 2 w=encode ls:=nth_encode _ _ (by simp)
  have h3:nth 3 w=List.replicate d true:=nth_encode _ _ (by simp)
  simp [makeInput,fields,clockPair,getRow,queryRow,h0,h1,h2,h3,w,PCMIndexFull.lookup_encoded,List.getD_eq_getElem?_getD]

/-- For valid dimensions the complete rectangle check is equivalent to
the native endpoint predicate and bounded family of native adjacent
predicates on the same supplied row list and dynamic unary index. -/
theorem indexed_clock_exact (b τ d:Nat) (ls:List Word)
    (hb:0<b) (hτ:0<τ) (hd:0<d) (hlen:ls.length=d+1):
    ClockRecord.check b τ d ls=true ↔
      endpoints (supplied b τ ls d)=true ∧
      ∀ i<d, adjacent (supplied b τ ls i)=true := by
  rw [full_clock_local b τ d ls hb hτ hd hlen]
  simp [endpoints,adjacent,endpoint_input,adjacent_input]

#print axioms fields_rep
#print axioms getRow_rep
#print axioms adjacent_rep
#print axioms endpoints_rep
#print axioms adjacent_input
#print axioms endpoint_input
#print axioms indexed_clock_exact
end ATG.PaperII.PCMClockIndexed
