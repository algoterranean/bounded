import Projection
import TupleWords
namespace G2444
open G2436 ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open PNP.TM PNP.Strings PNP.Complexity
noncomputable section

/-- A paid clock prefix, capacity and initial packed state are actual
formed terms. The index is a numerical value, not a unary word. -/
def tracePrefix {n k} (tm : TM k) (p : Polynomial) (a j : Term n) : Term n :=
 .app (runCode tm) ![prefixTerm (markedTime p a) j,markedCap p a,markedInit tm p a]

theorem tracePrefix_exact {n k} (tm : TM k) (p : Polynomial) (a j : Term n)
 (x : Args n) (raw : BitString) (ha : evalTerm a x=markNum raw)
 (hj : evalTerm j x≤p.eval raw.length) :
 evalTerm (tracePrefix tm p a j) x=
 pack (evalTerm (markedCap p a) x) (enc (steps tm (initConfig tm raw) (evalTerm j x))) := by
 let t:=evalTerm (markedTime p a) x
 let c:=evalTerm (markedCap p a) x
 let u:=evalTerm (prefixTerm (markedTime p a) j) x
 have hlen:(evalTerm (wordClock a) x).size=raw.length:=wordClock_exact _ _ _ ha
 have ht:t.size=Polynomial.eval p raw.length:=by
   change (evalTerm (markedTime p a) x).size=_
   rw [markedTime,polyClock_exact,hlen]
 have hc:c.size=2*(raw.length+t.size):=by
   change (evalTerm (markedCap p a) x).size=_
   rw [markedCap,mulClock_exact,cClock_exact,addClock_exact,hlen]
 have hu:u.size=evalTerm j x:=by
   change (evalTerm (prefixTerm (markedTime p a) j) x).size=_
   rw [G2428.size_bits,prefixTerm_exact,ATG.AdviceNative2431.prefix_paid_length]
   change evalTerm j x≤G2420.bits t
   rw [←G2428.size_bits,ht]
   exact hj
 have hp:evalTerm (markedInit tm p a) x=pack c (enc (initConfig tm raw)):=by
   rw [markedInit,packT_exact]
   change pack c _=_
   congr 1
   funext i
   rw [G2436.eval_subst]
   change evalTerm (initTerms tm i) (fun _=>evalTerm a x)=_
   rw [ha]
   exact congrFun (initTerms_exact tm raw) i
 have hcap:2*(max (initConfig tm raw).tape.left.length (initConfig tm raw).tape.right.length+t.size)≤c.size:=by
   rw [hc]
   cases raw <;> simp [initConfig,initTape] <;> omega
 have hsafe := stack_fits_capacity tm (initConfig tm raw) c t hcap
 unfold tracePrefix
 change evalCode (runCode tm) (fun i=>evalTerm (![prefixTerm (markedTime p a) j,markedCap p a,markedInit tm p a] i) x)=_
 rw [ATG.BinaryPVCompare.eval_vec3,hp]
 have he : (![u,c,pack c (enc (initConfig tm raw))] : Args 3)=push u ![c,pack c (enc (initConfig tm raw))] := by
   funext i;cases i using Fin.cases <;>rfl
 change evalCode (runCode tm) ![u,c,pack c (enc (initConfig tm raw))]=_
 rw [he,runCode_exact tm (initConfig tm raw) c u (fun l hl=>hsafe l (by rw [hu] at hl; exact hl.trans (ht ▸ hj))),hu]

/-- Decode any of the four physical components of indexed packed
configuration: state, head symbol, left and right stack. -/
def traceField {n k} (tm : TM k) (p : Polynomial) (a j : Term n) (i : Fin 4) : Term n :=
 splitT (markedCap p a) (tracePrefix tm p a j) i

theorem traceField_exact {n k} (tm : TM k) (p : Polynomial) (a j : Term n)
 (x : Args n) (raw : BitString) (ha : evalTerm a x=markNum raw)
 (hj : evalTerm j x≤p.eval raw.length) :
 ∀ i,evalTerm (traceField tm p a j i) x=
  enc (steps tm (initConfig tm raw) (evalTerm j x)) i := by
 let t:=evalTerm (markedTime p a) x
 let c:=evalTerm (markedCap p a) x
 have hlen:(evalTerm (wordClock a) x).size=raw.length:=wordClock_exact _ _ _ ha
 have ht:t.size=Polynomial.eval p raw.length:=by
   change (evalTerm (markedTime p a) x).size=_
   rw [markedTime,polyClock_exact,hlen]
 have hc:c.size=2*(raw.length+t.size):=by
   change (evalTerm (markedCap p a) x).size=_
   rw [markedCap,mulClock_exact,cClock_exact,addClock_exact,hlen]
 have hcap:2*(max (initConfig tm raw).tape.left.length (initConfig tm raw).tape.right.length+t.size)≤c.size:=by
   rw [hc]
   cases raw <;> simp [initConfig,initTape] <;> omega
 have hsafe := stack_fits_capacity tm (initConfig tm raw) c t hcap (evalTerm j x) (by rwa [ht])
 have he:=splitT_exact (markedCap p a) (tracePrefix tm p a j) x
 rw [tracePrefix_exact tm p a j x raw ha hj] at he
 have hH : enc (steps tm (initConfig tm raw) (evalTerm j x)) 1<4 := sym_lt _
 have hu:=unpack_pack c (enc (steps tm (initConfig tm raw) (evalTerm j x))) hsafe.1 hsafe.2 hH
 rw [hu] at he
 exact congrFun he

#print axioms tracePrefix_exact
#print axioms traceField_exact
end
end G2444
