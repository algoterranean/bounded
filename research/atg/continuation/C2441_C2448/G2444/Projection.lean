import MarkedList
namespace G2444
open G2436 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVFOL ATG.BinaryPVProof
noncomputable section

/-- Low-order physical slice and numerical remainder agree exactly, even
for malformed short words (missing payload bits are zero). -/
theorem decode_take (s : List Bool) (d : Nat) :
 decodeBits (s.take d)=decodeBits s % 2^d := by
 induction d generalizing s with
 | zero => simp [decodeBits,Nat.mod_one]
 | succ d ih =>
   cases s with
   | nil => simp [decodeBits]
   | cons b s =>
     simp only [List.take_succ_cons,decodeBits,ih,pow_succ]
     rw [Nat.mul_comm (2^d) 2]
     have hpow : 0<2^d := Nat.two_pow_pos _
     have hb:b.toNat<2 := by cases b <;>decide
     have hlow : 2*(decodeBits s%2^d)+b.toNat<2*2^d := by
       have h:=Nat.mod_lt (decodeBits s) hpow
       omega
     have he : 2*decodeBits s+b.toNat =
       (2*(decodeBits s%2^d)+b.toNat)+(2*2^d)*(decodeBits s/2^d) := by
       have hw:=Nat.mod_add_div (decodeBits s) (2^d)
       rw [Nat.mul_assoc]
       omega
     rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlow]

theorem decode_drop_one (s : List Bool) :
 decodeBits (s.drop 1)=decodeBits s/2 := by
 cases s with
 | nil => rfl
 | cons b s =>
   change decodeBits s=(2*decodeBits s+b.toNat)/2
   have hb : b.toNat<2 := by cases b <;>decide
   rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hb,Nat.zero_add]

theorem decode_slice (s : List Bool) (d : Nat) :
 decodeBits ((s.drop 1).take d)=(decodeBits s/2)%2^d := by
 rw [decode_take,decode_drop_one]

/-- In the historical Cook valuation the zeroth bit is the constant/chart
bit and the next d entries are the ordinary fixed-width witness. This
projection is an actual formed term, independent of SAT validity. -/
def projectTerm {n} (clock : Term n) : Term (n+1) :=
 modTerm (ms (.var 0) one) (powTerm two (liftTerm clock))

theorem projectTerm_exact {n} (clock : Term n) (x : Args n) (a : Nat) :
 evalTerm (projectTerm clock) (push a x)=
 decodeBits ((a.bits.drop 1).take (G2420.bits (evalTerm clock x))) := by
 rw [projectTerm,modTerm_exact,powTerm_exact,lift_exact,decode_slice,decode_bits]
 rfl

theorem project_marked_certificate {n} (clock : Term n) (x : Args n)
 (a : List Bool) (width : Nat)
 (hd : (evalTerm clock x).size=width) (ha : width+1≤a.length) :
 evalTerm (projectTerm clock) (push (markedWord a) x)=decodeBits ((a.drop 1).take width) := by
 rw [projectTerm_exact,←G2428.size_bits,hd,markedWord_bits]
 have hs : ((a++[true]).drop 1).take width=(a.drop 1).take width := by
   rw [List.drop_append_of_le_length (by omega)]
   rw [List.take_append_of_le_length (by simp;omega)]
 rw [hs]

/-- Representation of the exact native projection on arbitrary full advice
numeric coordinates, without a P query machine or a projection axiom. -/
theorem project_rep (U : Ultrafilter Nat) {n} (clock : Term n)
 (r : Fin n→Nat→Nat) (hr : ∀ j,ATG.AdviceNative2431.represented U (r j))
 (a : Nat→Nat) (ha : ATG.AdviceNative2431.represented U a) :
 ATG.AdviceNative2431.represented U (fun m=>
   decodeBits (((a m).bits.drop 1).take (G2420.bits (evalTerm clock (fun j=>r j m))))) := by
 let rr : Fin (n+1)→Nat→Nat := Fin.cases a r
 have hh:∀ j,ATG.AdviceNative2431.represented U (rr j) := by
   intro j;cases j using Fin.cases
   · exact ha
   · exact hr _
 have h := (ATG.AdviceNative2431.fullHull U).term_rep (projectTerm clock) rr hh
 apply ATG.AdviceNative2431.represented_equiv U h
 apply Filter.Eventually.of_forall
 intro m
 have he:(fun j=>rr j m)=push (a m) (fun j=>r j m) := by
   funext j;cases j using Fin.cases <;>rfl
 rw [he,projectTerm_exact]

#print axioms decode_take
#print axioms decode_drop_one
#print axioms projectTerm_exact
#print axioms project_marked_certificate
#print axioms project_rep
end
end G2444
