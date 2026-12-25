import PaperIIDynamicTraceInitial
import PaperIIDynamicTraceAssembly
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.DynamicStepEmit
open PaperI.Native PCMKernelClosure PCMWireFields PCMRecordTransition ConePack
open CanonicalClockNative (U)
open Loader (Legal markedCode serialize_exact)
open FairProducer

/-- The original deterministic iteration, with no real source row or
sensor replaced by advice. The supplied horizon bounds every actual
head location through index i≤T. -/
def cfgAt (A:Code) (F:Word) (T i:Nat):Config:=
  iterate (step .decision (some A) F) (initial .decision (some A) T) i

def rowAt (A:Code) (F:Word) (T i:Nat):Word :=
  encode (physicalFields (encodeWire .decision A.q F.length T (cfgAt A F T i)))

theorem cfgAt_inv (A:Code) (F:Word) (T i:Nat) (hA:Legal .decision A):
    Inv .decision (some A) F T i (cfgAt A F T i):=
  iterate_inv .decision A F T i (serialize_exact .decision A hA)

theorem cfgAt_shape (A:Code) (F:Word) (T i:Nat) (hA:Legal .decision A) (hi:i≤T):
    LocalShape .decision A.q F.length T (cfgAt A F T i):=by
  let c:=cfgAt A F T i
  have ⟨hs,hin,hh,hb,hc,hv,ho⟩:=cfgAt_inv A F T i hA
  refine ⟨hs,by omega,hh,hc,?_,?_,?_⟩
  · intro j hj
    have hj':j<c.workHeads.length:=by rw [hh];exact hj
    exact lt_of_le_of_lt (hb _ (getD_mem hj')) (by omega)
  · intro j hj
    have hj':j<c.workCells.length:=by rw [hc];exact hj
    exact (hv _ (getD_mem hj')).1
  · intro j hj a ha
    have hj':j<c.workCells.length:=by rw [hc];exact hj
    exact (hv _ (getD_mem hj')).2 a ha

theorem rowAt_good (A:Code) (F:Word) (T i:Nat) (hA:Legal .decision A) (hi:i≤T):
    (wireCodec .decision A.q F.length T).good (encodeWire .decision A.q F.length T (cfgAt A F T i)):=
  encodeWire_packable (cfgAt_inv _ _ _ _ hA) hi

theorem rowAt_initial (A:Code) (F:Word) (T:Nat) (hA:Legal .decision A):
    initialRow (DynamicTraceAssembly.input A F T)=rowAt A F T 0 :=
  initialRow_exact A F T hA

/-- Exact encoded row length, including the ConePack overhead, rather
than just the bare flattened physical width. The row size doesn't
depend on time i or actual state contents. -/
theorem rowAt_length (A:Code) (F:Word) (T i:Nat) (hA:Legal .decision A) (hi:i≤T):
    (rowAt A F T i).length=2*A.q+2*F.length+30*T+67 :=by
  let w:=encodeWire .decision A.q F.length T (cfgAt A F T i)
  have hw:(wireCodec .decision A.q F.length T).good w:=rowAt_good _ _ _ _ hA hi
  change (encode (physicalFields w)).length=_
  rw [encode_exact,←List.length_flatten,←physicalFields_flatten .decision A.q F.length T w hw,
    (wireCodec .decision A.q F.length T).encode_size _ hw,
    physicalFields_length .decision A.q F.length T w hw,wireCodec_size]
  simp [tapes,outWidth] <;> omega

theorem marked_length_ge_q (A:Code) (hA:Legal .decision A):A.q≤(markedCode .decision A).length :=by
  obtain ⟨D,hE,hq,hD,hr,ha⟩:=parseMarked_exact (serialize_exact .decision A hA)
  rw [hE]
  simp [mark] <;> omega

theorem paramLength (A:Code) (F:Word) (T:Nat):
    (DynamicTraceAssembly.input A F T).length=2*((markedCode .decision A).length+F.length+T)+7:=by
  rw [DynamicTraceAssembly.input,encode_exact]
  simp [U] <;> omega

/-- Any exact row fits a uniform fixed polynomial cap in the literal
parameter encoding. The stronger linear bound is explicit. -/
theorem rowAt_linear (A:Code) (F:Word) (T i:Nat) (hA:Legal .decision A) (hi:i≤T):
    (rowAt A F T i).length≤15*(DynamicTraceAssembly.input A F T).length :=by
  rw [rowAt_length _ _ _ _ hA hi,paramLength]
  have hq:=marked_length_ge_q A hA
  omega

theorem rowAt_cap (A:Code) (F:Word) (T i:Nat) (hA:Legal .decision A) (hi:i≤T):
    (rowAt A F T i).length≤((DynamicTraceAssembly.input A F T).length+2)^5 :=by
  have h:=rowAt_linear A F T i hA hi
  let n:=(DynamicTraceAssembly.input A F T).length
  have hx:15≤(n+2)^4:=by
    have he:=Nat.pow_le_pow_left (show 2≤n+2 by omega) 4
    norm_num at he
    omega
  have hm:=Nat.mul_le_mul (show n≤n+2 by omega) hx
  calc
    _≤15*n:=h
    _=n*15:=by omega
    _≤(n+2)*(n+2)^4:=hm
    _=(n+2)^4*(n+2):=Nat.mul_comm _ _
    _=(n+2)^5:=(Nat.pow_succ _ _).symm

end ATG.PaperII.DynamicStepEmit
#print axioms ATG.PaperII.DynamicStepEmit.cfgAt_inv
#print axioms ATG.PaperII.DynamicStepEmit.cfgAt_shape
#print axioms ATG.PaperII.DynamicStepEmit.rowAt_good
#print axioms ATG.PaperII.DynamicStepEmit.rowAt_initial
#print axioms ATG.PaperII.DynamicStepEmit.rowAt_length
#print axioms ATG.PaperII.DynamicStepEmit.marked_length_ge_q
#print axioms ATG.PaperII.DynamicStepEmit.paramLength
#print axioms ATG.PaperII.DynamicStepEmit.rowAt_linear
#print axioms ATG.PaperII.DynamicStepEmit.rowAt_cap
