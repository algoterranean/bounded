import MarkedOutput
namespace G2436
open ATG.BinaryPVCut ATG.BinaryPVFormation Filter
noncomputable section

theorem bitPayload_cons (h : Bool) (b : Nat→Bool) (k : Nat) :
 bitPayload (fun j=>if j=0 then h else b (j-1)) (k+1)=h.toNat+2*bitPayload b k := by
 induction k with
 | zero =>
   cases h <;>rfl
 | succ k ih =>
   change bitPayload (fun j=>if j=0 then h else b (j-1)) (k+1)+
     (if (if k+1=0 then h else b (k+1-1)) then 2^(k+1) else 0)=_
   rw [ih,bitPayload]
   simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
   cases b k <;> simp [pow_succ] <;> omega

theorem bitPayload_congr {b c : Nat→Bool} {k : Nat} (h : ∀ i<k,b i=c i) :
 bitPayload b k=bitPayload c k := by
 induction k with
 | zero => rfl
 | succ k ih =>
   rw [bitPayload,bitPayload,ih (fun i hi=>h i (by omega)),h k (by omega)]

theorem bitPayload_list (w : List Bool) :
 bitPayload (fun i=>w[i]?.getD false) w.length=decodeBits w := by
 induction w with
 | nil => rfl
 | cons b r ih =>
   rw [List.length_cons]
   have he : (fun i=>(b::r)[i]?.getD false) = (fun j=>if j=0 then b else r[j-1]?.getD false) := by
     funext i
     cases i <;>simp
   rw [he,bitPayload_cons b (fun i=>r[i]?.getD false) r.length,ih]
   cases b <;>simp [decodeBits,Nat.add_comm]

/-- Physical word marker: integer coding preserves even all-zero words and
trailing zeros, because the length marker is the highest bit. -/
def markedWord (w : List Bool) : Nat := 2^w.length+decodeBits w

theorem markedWord_bits (w : List Bool) : (markedWord w).bits=w++[true] := by
 have hd : decodeBits (w++[true])=markedWord w := by
   induction w with
   | nil => rfl
   | cons b r ih =>
     change 2*decodeBits (r++[true])+b.toNat=2^((b::r).length)+decodeBits (b::r)
     rw [ih]
     simp only [markedWord,List.length_cons,pow_succ,decodeBits]
     omega
 rw [←hd]
 exact decode_canon_bits _ (by right; simp)

theorem marked_word_output {n} (p b : Code (n+1)) (clock : Term n) (x : Args n)
 (w : List Bool) (hL : w.length≤G2420.bits (evalTerm clock x))
 (present : ∀ j<w.length,evalCode p (push j x)≠0)
 (absent : ∀ j,w.length≤j→j<G2420.bits (evalTerm clock x)→evalCode p (push j x)=0)
 (hb : ∀ j<w.length,evalCode b (push j x)≠0 ↔ w[j]?.getD false=true) :
 evalTerm (markedTerm p b clock) x=markedWord w := by
 rw [marked_output_exact p b clock x w.length hL present absent _ hb,bitPayload_list]
 rfl

/-- Actual numerical advice representability of the physical marked word
from two formed queries and one formed clock, modulo a large set. -/
theorem marked_output_rep (U : Ultrafilter Nat) {n} (p b : Code (n+1))
 (clock : Term n) (r : Fin n→Nat→Nat) (hr : ∀ j,ATG.AdviceNative2431.represented U (r j))
 (w : Nat→List Bool)
 (h : ∀ᶠ m in (U : Filter Nat),
   (w m).length≤G2420.bits (evalTerm clock (fun j=>r j m)) ∧
   (∀ i<(w m).length,evalCode p (push i (fun j=>r j m))≠0) ∧
   (∀ i, (w m).length ≤ i → i < G2420.bits (evalTerm clock (fun j=>r j m)) → evalCode p (push i (fun j=>r j m))=0) ∧
   (∀ i<(w m).length,evalCode b (push i (fun j=>r j m))≠0↔(w m)[i]?.getD false=true)) :
 ATG.AdviceNative2431.represented U (fun m=>markedWord (w m)) := by
 have hrep := (ATG.AdviceNative2431.fullHull U).term_rep (markedTerm p b clock) r hr
 exact ATG.AdviceNative2431.represented_equiv U hrep
   (h.mono (fun m hm=>(marked_word_output p b clock (fun j=>r j m) (w m) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2).symm))

#print axioms bitPayload_list
#print axioms markedWord_bits
#print axioms marked_word_output
#print axioms marked_output_rep
end
end G2436
