import PaidCircuit2626
namespace D2626
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare
open ATG.BinaryPVIteration ATG.BinaryPVSelect D2554.Formed D2562 D2578
noncomputable section
set_option maxHeartbeats 3000000

-- t is the literal paid prefix length clock, n the paid input width,
-- g the paid gate count. The assignment for row j is binary j.
def tableBit : Term 6:=.app circuitValue ![.var 3,.var 4,.var 5,.var 1]
def tableStep : Code 6:=.compose (addBitT (.var 2) (.var 0) (.var 1) tableBit)
def tableBound : Code 5:=.compose (sh (.var 1) one)
def tableLoop : Code 5:=iterCode (.compose z) tableStep tableBound
def prefixCode : Code 4:=.compose (.app tableLoop ![.var 0,.var 0,.var 1,.var 2,.var 3])
def tableState (t n g c:Nat)(j:Nat):Nat:=stage (.compose z) tableStep ![t,n,g,c] j

theorem tableStep_exact (t n g c a j:Nat):
    evalCode tableStep (stepArgs a j ![t,n,g,c])=
      (a+output n g c j*2^(min t.size j))%2^t.size:=by
  let e:Args 6:=stepArgs a j ![t,n,g,c]
  change evalTerm (addBitT (.var 2) (.var 0) (.var 1) tableBit) e=_
  rw [addBitT_exact]
  have h:evalTerm tableBit e=output n g c j:=by
    change evalCode circuitValue (fun k=>evalTerm (![.var 3,.var 4,.var 5,.var 1] k) e)=_
    have hv:(fun k=>evalTerm (![.var 3,.var 4,.var 5,.var 1] k) e)=![n,g,c,j]:=by
      funext k
      cases k using Fin.cases with
      | zero=>rfl
      | succ k=>cases k using Fin.cases with
        | zero=>rfl
        | succ k=>cases k using Fin.cases with
          | zero=>rfl
          | succ k=>rw [Fin.eq_zero k];rfl
    rw [hv,circuitValue_exact]
  rw [h];rfl

theorem output_le (n g c j:Nat):output n g c j≤1:=by
  unfold output
  split
  · omega
  · exact bitAt_le _ _

theorem table_zero (t n g c:Nat):tableState t n g c 0=0:=rfl
theorem table_succ (t n g c j:Nat):tableState t n g c (j+1)=
    (tableState t n g c j+output n g c j*2^(min t.size j))%2^t.size:=tableStep_exact _ _ _ _ _ _

theorem table_width (t n g c j:Nat):tableState t n g c j<2^(min t.size j):=by
  induction j with
  | zero=>rw [table_zero];simp
  | succ j ih=>
    rw [table_succ]
    by_cases h:j < t.size
    · have h1:min t.size j=j:=Nat.min_eq_right h.le
      have h2:min t.size (j+1)=j+1:=Nat.min_eq_right (by omega)
      rw [h1] at ih ⊢
      rw [h2]
      have hb:output n g c j*2^j≤2^j:=by have B:=Nat.mul_le_mul_right (2^j) (output_le n g c j);simpa using B
      have ha:tableState t n g c j+output n g c j*2^j<2^(j+1):=by rw [pow_succ];omega
      rw [Nat.mod_eq_of_lt (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      exact ha
    · rw [Nat.min_eq_left (by omega:t.size≤j+1)]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem prefix_exact (t n g c:Nat):evalCode prefixCode ![t,n,g,c]=tableState t n g c t.size:=by
  change evalCode tableLoop (fun j=>evalTerm (![.var 0,.var 0,.var 1,.var 2,.var 3] j) ![t,n,g,c])=_
  have hv:(fun j=>evalTerm (![.var 0,.var 0,.var 1,.var 2,.var 3] j) (![t,n,g,c]:Args 4))=push t ![t,n,g,c]:=by
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>rw [Fin.eq_zero j];rfl
  rw [hv,tableLoop,iter_eval]
  · rfl
  · intro k
    change tableState t n g c k.size≤2^(t.size*Nat.size 1)
    rw [Nat.size_one,Nat.mul_one]
    exact (table_width t n g c k.size).le.trans (Nat.pow_le_pow_right (by decide) (Nat.min_le_left ..))

theorem bitAt_test (a i:Nat):a.testBit i=decide (bitAt a i=1):=by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rfl

theorem bitAt_eq_of_test {a b i j:Nat}(h:a.testBit i=b.testBit j):bitAt a i=bitAt b j:=by
  rw [bitAt_test,bitAt_test] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bitAt_le a i) with ha|ha <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bitAt_le b j) with hb|hb <;>
    simp_all

theorem append_bit (a b j i:Nat)(ha:a < 2^j)(hb:b ≤ 1)(hi:i ≤ j):
    bitAt (a+b*2^j) i=if i=j then b else bitAt a i:=by
  have h:=Nat.testBit_two_pow_mul_add b ha i
  rw [Nat.mul_comm (2^j) b,Nat.add_comm (b*2^j) a] at h
  by_cases he:i=j
  · subst i
    rw [if_pos rfl]
    simp only [Nat.lt_irrefl,if_false,Nat.sub_self] at h
    have h2:=bitAt_eq_of_test h
    have h0:bitAt b 0=b%2:=by simp [bitAt,msp]
    rw [h0] at h2
    rw [Nat.mod_eq_of_lt (by omega)] at h2
    exact h2
  · rw [if_neg he]
    rw [if_pos (by omega:i<j)] at h
    exact bitAt_eq_of_test h

theorem table_bits (t n g c j:Nat)(hj:j≤t.size):
    ∀ i<j,bitAt (tableState t n g c j) i=output n g c i:=by
  induction j with
  | zero=>omega
  | succ j ih=>
    intro i hi
    have hh:j < t.size:=by omega
    have ha:=table_width t n g c j
    rw [Nat.min_eq_right hh.le] at ha
    have hb:=output_le n g c j
    have H:tableState t n g c j+output n g c j*2^j<2^(j+1):=by
      have hm:=Nat.mul_le_mul_right (2^j) hb
      rw [Nat.one_mul] at hm
      rw [pow_succ];omega
    rw [table_succ,Nat.min_eq_right hh.le,Nat.mod_eq_of_lt
      (H.trans_le (Nat.pow_le_pow_right (by decide) hj)),append_bit _ _ _ _ ha hb (by omega)]
    by_cases h:i=j
    · simp [h]
    · rw [if_neg h];exact ih (by omega) i (by omega)

theorem literal_prefix (t n g c:Nat):
    evalCode prefixCode ![t,n,g,c]<2^t.size ∧
    ∀ i<t.size,bitAt (evalCode prefixCode ![t,n,g,c]) i=output n g c i:=by
  rw [prefix_exact]
  have hw:=table_width t n g c t.size
  rw [Nat.min_self] at hw
  exact ⟨hw,table_bits _ _ _ _ _ (Nat.le_refl _)⟩

#print axioms tableStep_exact
#print axioms table_width
#print axioms prefix_exact
#print axioms table_bits
#print axioms literal_prefix
end
end D2626
