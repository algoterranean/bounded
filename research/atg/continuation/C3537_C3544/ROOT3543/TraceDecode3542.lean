import GameShape3542
import PaperIStandardClocked

namespace G3510
open ATG.TwoSorted ATG.StandardV0 ATG.BinaryPVConcreteBridge
open PaperI.Native PaperI.NativeFormula PaperI.TerminalFormula PaperI.RankFormula
open PaperI.ActualDecisionSyntax PaperI.StandardClocked
noncomputable section
set_option maxHeartbeats 3000000

-- Actual historical decision packed trace length, no arbitrary row proxy.
def nativeTraceLen (q n T:Nat):Nat:=
  (q+2)*width q+(T+1)*(q+2+(n+2)+15*(T+1))+1

theorem traceLen_strict (q n :Nat){a b:Nat}(h:a<b):nativeTraceLen q n a<nativeTraceLen q n b:=by
  unfold nativeTraceLen
  have hp:0<q+2+(n+2)+15*(a+1):=by omega
  have hr:q+2+(n+2)+15*(a+1)≤q+2+(n+2)+15*(b+1):=by omega
  have hmul: (a+1)*(q+2+(n+2)+15*(a+1)) < (b+1)*(q+2+(n+2)+15*(b+1)):=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hp) (Nat.mul_le_mul_left _ hr)
  omega

theorem traceLen_inj (q n:Nat){a b:Nat}(h:nativeTraceLen q n a=nativeTraceLen q n b):a=b:=by
  rcases Nat.lt_trichotomy a b with hlt|he|hgt
  · exact False.elim ((Nat.ne_of_lt (traceLen_strict q n hlt)) h)
  · exact he
  · exact False.elim ((Nat.ne_of_gt (traceLen_strict q n hgt)) h)

theorem traceLen_pays (q n T:Nat):T≤nativeTraceLen q n T:=by
  unfold nativeTraceLen
  have h:(T+1)*1≤(T+1)*(q+2+(n+2)+15*(T+1)):=
    Nat.mul_le_mul_left _ (by omega)
  omega

-- Exact enumerable scan of a horizon already paid by the full trace
-- length L; it never simulates the actual code or computes n^d.
def timeScan (q n L:Nat):List Nat→Option Nat
 | []=>none
 | t::ts=>if nativeTraceLen q n t=L then some t else timeScan q n L ts

theorem timeScan_exact (q n L t:Nat)(ts:List Nat)(h:t∈ts)
    (he:nativeTraceLen q n t=L):timeScan q n L ts=some t:=by
  induction ts with
  | nil=>simp at h
  | cons a ts ih=>
    unfold timeScan
    by_cases ha:nativeTraceLen q n a=L
    · rw [if_pos ha,traceLen_inj q n (ha.trans he.symm)]
    · rw [if_neg ha]
      simp only [List.mem_cons] at h
      rcases h with rfl|h
      · exact False.elim (ha he)
      · exact ih h

def inferTime (q n L:Nat):Option Nat:=timeScan q n L (List.range (L+1))

theorem inferTime_exact (q n t:Nat):inferTime q n (nativeTraceLen q n t)=some t:=by
  apply timeScan_exact
  · exact List.mem_range.mpr (by have h:=traceLen_pays q n t;omega)
  · rfl

theorem actual_trace_len {E F Z:stdCanonical.Str}{q b n T:Nat}{v:Bool}
    (h:Eval stdCanonical (terminalNums stdCanonical q b n T) (terminalStrings stdCanonical E F Z) (firstRecord v)):
    ∃C raw,parseMarked .decision E.val=some C∧q=C.q∧b=width C.q∧F.val=mark raw∧n=raw.length∧
      Z.val.length=nativeTraceLen q n T:=by
  obtain ⟨C,raw,R,rows,cs,hp,hq,hb,hF,hn,hgood,hpack,_,_,_⟩:=
    firstRecord_sound ((std_firstRecord_eval E F Z q b n T v).mp h)
  refine ⟨C,raw,hp,hq,hb,hF,hn,?_⟩
  rw [hpack,packTrace_length hgood,hq,hn]
  simp [nativeTraceLen,tapes,outWidth]

theorem actual_trace_infer {E F Z:stdCanonical.Str}{q b n T:Nat}{v:Bool}
    (h:Eval stdCanonical (terminalNums stdCanonical q b n T) (terminalStrings stdCanonical E F Z) (firstRecord v)):
    inferTime q n Z.val.length=some T:=by
  obtain ⟨_,_,_,_,_,_,_,hl⟩:=actual_trace_len h
  rw [hl]
  exact inferTime_exact q n T

#print axioms traceLen_strict
#print axioms traceLen_inj
#print axioms traceLen_pays
#print axioms timeScan_exact
#print axioms inferTime_exact
#print axioms actual_trace_len
#print axioms actual_trace_infer
end
end G3510
