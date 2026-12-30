import RowVerifier
import PackedOccurrence
namespace D2570
open ATG.BinaryPVFormation ATG.BinaryPVCut NativeERSound2537

theorem formed_bit_test (x j:Nat):D2562.bitAt x j=1 ↔ x.testBit j=true:=by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  rfl

theorem digitOf_eq (s r j:Nat):D2562.digitOf s r j=digit (2^s.size) r j:=by
  unfold D2562.digitOf digit
  rw [Nat.pow_mul]

/-- No opacity at this boundary: accepted old native resolution steps
    have an exact formed local checker row, under explicit paid cell
    width, source clock and occurrence-preserving prior DB. -/
theorem native_formed_row (s n:Nat)(db:List Clause)(rows:List Nat)
    (i j:Nat)(p:Lit)(C:Clause)
    (H:DenseDB (2^s.size) db rows)
    (hclock:db.length≤s.size)
    (hc:clauseMask C<2^s.size)
    (hi:i<2^s.size)(hj:j<2^s.size)(hp:index p<2^s.size)
    (h:step (n,db) (.resolution i j p C)=some (n,db++[C])) :
    let B:=2^s.size
    let r:=encodeRow B (clauseMask C) i j (index p)
    evalCode D2562.packedResolution ![db.length,pack (B^4) rows,r,s]=1 ∧
    DenseDB B (db++[C]) (rows++[r]) ∧ r<B^4 :=by
  extract_lets B r
  obtain ⟨A,D,hA,hD,hpA,hpD,hset,hbound⟩:=(native_resolution_mask _ _ _ _ _ _).mp h
  have h1:i<db.length:=(List.getElem?_eq_some_iff.mp hA).choose
  have h2:j<db.length:=(List.getElem?_eq_some_iff.mp hD).choose
  have hb:2^(4*s.size)=B^4:=by
    dsimp [B];rw [Nat.mul_comm,Nat.pow_mul]
  have d0:D2562.digitOf s r 0=clauseMask C:=encodeRow_field0 hc
  have d1:D2562.digitOf s r 1=i:=by rw [digitOf_eq];exact encodeRow_field1 hc hi
  have d2:D2562.digitOf s r 2=j:=by rw [digitOf_eq];exact encodeRow_field2 hc hi hj
  have d3:D2562.digitOf s r 3=index p:=by rw [digitOf_eq];exact encodeRow_field3 hc hi hj hp
  have ka:D2562.digitOf s (G2420.digit (B^4) (pack (B^4) rows) i) 0=clauseMask A :=
    dense_lookup H hA
  have kd:D2562.digitOf s (G2420.digit (B^4) (pack (B^4) rows) j) 0=clauseMask D :=
    dense_lookup H hD
  have br:r<B^4:=encodeRow_bound hc hi hj hp
  refine ⟨?_,dense_append H C r br (encodeRow_field0 hc),br⟩
  rw [D2562.packedResolution_exact,d0,d1,d2,d3,hb,ka,kd]
  refine ⟨hclock,h1,h2,?_⟩
  rw [D2562.resCode_exact]
  refine ⟨(formed_bit_test _ _).mpr hpA,?_,?_⟩
  · exact (formed_bit_test _ _).mpr hpD
  · intro k
    unfold D2562.wanted
    rw [formed_bit_test,formed_bit_test,formed_bit_test]
    exact hset k

/-- The actual historical append term, on a paid record-clock x
    and field descriptor s, equals the literal occurrence extension.
    Earlier metadata is retained, not regenerated from clauses. -/
theorem formed_occurrence_append (s x:Nat)(rows:List Nat)(r:Nat)
    (hx:x.size=rows.length):
    evalTerm
      (D2554.Formed.appendCell (D2562.frameT (.var 0)) (.var 1) (.var 2) (.var 3))
      ![s,x,pack ((2^s.size)^4) rows,r] =
    pack ((2^s.size)^4) (rows++[r]) :=by
  rw [D2554.Formed.appendCell_exact,pack_append]
  have hf:=D2562.frame_exact (.var 0) (![s,x,pack ((2^s.size)^4) rows,r]:Args 4)
  change (evalTerm (D2562.frameT (.var 0)) ![s,x,pack ((2^s.size)^4) rows,r]).size=4*s.size at hf
  rw [hf]
  unfold G2420.append
  change pack ((2^s.size)^4) rows+r*(2^(4*s.size))^(G2420.bits x)=_
  rw [←D2554.Formed.size_bits,hx,Nat.mul_comm 4 s.size,Nat.pow_mul]

#print axioms formed_occurrence_append
#print axioms native_formed_row
end D2570
