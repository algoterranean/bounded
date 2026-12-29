import MarkedList
import OrdinaryDecision2438

namespace G2444
open G2436 ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.BinaryPVFOL ATG.BinaryPVBaseAxioms
open PNP.Complexity
noncomputable section

/-- Presence and bit predicates on the actual self-delimiting ordinary
tuple language used by A2438. Neither is assumed to be a formed code. -/
def wordPresent {n} (f : Args n→List Bool) (x : Args (n+1)) : Prop :=
 x 0 < (f (tail x)).length
def wordBit {n} (f : Args n→List Bool) (x : Args (n+1)) : Prop :=
 (f (tail x))[x 0]?.getD false=true

theorem mark_eq (w : List Bool) : G2436.markedWord w = markNum w := by
 rw [←decode_bits (G2436.markedWord w),G2436.markedWord_bits]
 rfl

/-- Given ordinary P tuple deciders and an actual ordinary polynomial output
cap, compile the entire word into one formed numerical term. The proof
uses A2438's actual TM interpreter for both queries, an actual cap clock,
and G2436's actual bounded marked-word iteration. -/
theorem tuple_word_formed {n} (f : Args n→List Bool)
 (hp : inP (tupleLang (wordPresent f))) (hb : inP (tupleLang (wordBit f)))
 (cap : Polynomial) (hlen : ∀ x,(f x).length≤Polynomial.eval cap (rawTuple x).length) :
 ∃ t : Term n,∀ x,evalTerm t x=markNum (f x) := by
 obtain ⟨p,hp⟩:=tuple_P_formed (wordPresent f) hp
 obtain ⟨b,hb⟩:=tuple_P_formed (wordBit f) hb
 refine ⟨markedTerm p b (certClock cap),fun x=>?_⟩
 have hc : (f x).length≤G2420.bits (evalTerm (certClock cap) x) := by
   rw [←G2428.size_bits,certClock_exact]
   exact hlen x
 rw [←mark_eq]
 apply marked_word_output p b _ x (f x) hc
 · intro j hj
   have h := (hp (push j x)).2
   unfold wordPresent at h
   rw [push_zero,push_tail] at h
   rw [h.mpr hj]
   decide
 · intro j hj _
   obtain ⟨hle,h⟩:=hp (push j x)
   unfold wordPresent at h
   rw [push_zero,push_tail] at h
   by_contra hn
   have h1 : evalCode p (push j x)=1 := by omega
   exact (Nat.not_lt_of_ge hj) (h.mp h1)
 · intro j hj
   obtain ⟨hle,h⟩:=hb (push j x)
   unfold wordBit at h
   rw [push_zero,push_tail] at h
   exact ⟨fun hne=>h.mp (by omega),fun hf hn=>by have h1:=h.mpr hf;omega⟩

/-- Actual full numerical advice closure, for all arbitrary represented
parameter sequences, of the compiled output. -/
theorem tuple_word_rep {n} (U : Ultrafilter Nat) (f : Args n→List Bool)
 (hp : inP (tupleLang (wordPresent f))) (hb : inP (tupleLang (wordBit f)))
 (cap : Polynomial) (hlen : ∀ x,(f x).length≤Polynomial.eval cap (rawTuple x).length)
 (r : Fin n→Nat→Nat) (hr : ∀ j,ATG.AdviceNative2431.represented U (r j)) :
 ATG.AdviceNative2431.represented U (fun m=>markNum (f (fun j=>r j m))) := by
 obtain ⟨t,ht⟩:=tuple_word_formed f hp hb cap hlen
 have h := (ATG.AdviceNative2431.fullHull U).term_rep t r hr
 exact ATG.AdviceNative2431.represented_equiv U h
   (Filter.Eventually.of_forall (fun m=>(ht _).symm))

#print axioms mark_eq
#print axioms tuple_word_formed
#print axioms tuple_word_rep
end
end G2444
