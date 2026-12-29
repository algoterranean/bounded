import LengthBound
namespace G2436
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVNamedPower ATG.BinaryPVCut
open ATG.AdviceNative2431
noncomputable section

def probe {n} (p : Code (n+1)) : Term (n+3) :=
 .app p (Fin.cases (.var 1) (fun j=>.var j.succ.succ.succ))

def bitPower {n} : Term (n+3) :=
 powTerm two (prefixTerm (.var 2) (.var 1))

def markedStep {n} (p b : Code (n+1)) : Code (n+3) :=
 .compose (chooseT (probe p)
   (add (.var 0) (mul (succ (nzT (probe b))) bitPower)) (.var 0))

def markedBound {n} : Code (n+2) :=
 .compose (mul two (sh (.var 0) one))

def markedStage {n} (p b : Code (n+1)) (clock : Nat) (x : Args n) (j : Nat) : Nat :=
 stage (.compose one) (markedStep p b) (push clock x) j

theorem probe_exact {n} (p : Code (n+1)) (z j t : Nat) (x : Args n) :
 evalTerm (probe p) (stepArgs z j (push t x))=evalCode p (push j x) := by
 unfold probe
 change evalCode p _=_
 congr 1
 funext i
 cases i using Fin.cases <;>rfl

theorem bitPower_exact {n} (z j t : Nat) (x : Args n) :
 evalTerm bitPower (stepArgs z j (push t x))=2^(min j (G2420.bits t)) := by
 rw [bitPower,powTerm_exact,prefixTerm_exact]
 change 2^G2420.bits (G2420.pref t j)=_
 rw [G2420.pref,bits_div_pow]
 congr 1
 omega

theorem markedStep_exact {n} (p b : Code (n+1)) (z j t : Nat) (x : Args n) :
 evalCode (markedStep p b) (stepArgs z j (push t x))=
  if evalCode p (push j x)=0 then z else
    z+(1+(if evalCode b (push j x)=0 then 0 else 1))*2^(min j (G2420.bits t)) := by
 change evalTerm (chooseT (probe p) (add (.var 0) (mul (succ (nzT (probe b))) bitPower)) (.var 0)) _=_
 rw [chooseTerm_exact,probe_exact]
 change (if evalCode p (push j x)=0 then z else
    z+(evalCode nzCode (fun _=>evalTerm (probe b) (stepArgs z j (push t x)))+1)*
      evalTerm bitPower (stepArgs z j (push t x)))=_
 rw [nz_exact,probe_exact,bitPower_exact,Nat.add_comm 1]

theorem markedStage_bound {n} (p b : Code (n+1)) (t : Nat) (x : Args n) (j : Nat) :
 markedStage p b t x j < 2^(j+1) := by
 induction j with
 | zero => change 1<2; decide
 | succ j ih =>
   change evalCode (markedStep p b) (stepArgs (markedStage p b t x j) j (push t x))<_
   rw [markedStep_exact]
   by_cases hp:evalCode p (push j x)=0
   · rw [if_pos hp,pow_succ]
     have hpos := Nat.two_pow_pos (j+1)
     omega
   · rw [if_neg hp,pow_succ,pow_succ]
     have hh : 2^(min j (G2420.bits t))≤2^j := Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)
     have hb : (1+(if evalCode b (push j x)=0 then 0 else 1))*2^(min j (G2420.bits t))≤2*2^j := by
       apply Nat.mul_le_mul _ hh
       split <;> omega
     rw [pow_succ] at ih
     omega

def markedTerm {n} (p b : Code (n+1)) (clock : Term n) : Term n :=
 .app (iterCode (.compose one) (markedStep p b) markedBound)
   (Fin.cases clock (Fin.cases clock Term.var))

theorem markedTerm_exact {n} (p b : Code (n+1)) (clock : Term n) (x : Args n) :
 evalTerm (markedTerm p b clock) x=
 markedStage p b (evalTerm clock x) x (G2420.bits (evalTerm clock x)) := by
 change evalCode (iterCode (.compose one) (markedStep p b) markedBound)
   (fun j=>evalTerm (Fin.cases clock (Fin.cases clock Term.var) j) x)=_
 have he : (fun j=>evalTerm (Fin.cases clock (Fin.cases clock Term.var) j) x)=
    push (evalTerm clock x) (push (evalTerm clock x) x) := by
   funext j;cases j using Fin.cases
   · rfl
   · rename_i k;cases k using Fin.cases <;>rfl
 rw [he,←G2428.size_bits]
 apply iter_eval
 intro c
 change markedStage p b (evalTerm clock x) x c.size ≤ 2*2^(c.size*(1:Nat).size)
 rw [Nat.size_one,Nat.mul_one]
 have hh := markedStage_bound p b (evalTerm clock x) x c.size
 rw [pow_succ] at hh
 omega

/-- Actual numeric little-endian payload of the first k bits. -/
def bitPayload (b : Nat→Bool) : Nat→Nat
 | 0=>0
 | j+1=>bitPayload b j+(if b j then 2^j else 0)

theorem markedStage_prefix {n} (p b : Code (n+1)) (clock : Nat) (x : Args n)
 (L : Nat) (hL : L≤G2420.bits clock)
 (present : ∀ j<L,evalCode p (push j x)≠0)
 (bits : Nat→Bool)
 (hb : ∀ j<L,(evalCode b (push j x)≠0 ↔ bits j=true)) :
 ∀ k≤L,markedStage p b clock x k=2^k+bitPayload bits k := by
 intro k hk
 induction k with
 | zero => rfl
 | succ k ih =>
   have hk' : k<L := by omega
   change evalCode (markedStep p b) (stepArgs (markedStage p b clock x k) k (push clock x))=_
   rw [markedStep_exact,if_neg (present k hk'),Nat.min_eq_left (by omega : k≤G2420.bits clock),
      ih (by omega),bitPayload,pow_succ]
   cases hbit:bits k
   · have he:evalCode b (push k x)=0 := Classical.byContradiction (fun hn=>by simpa [hbit] using (hb k hk').mp hn)
     simp [he];omega
   · have he:evalCode b (push k x)≠0 := (hb k hk').mpr hbit
     simp [he];omega

theorem markedStage_suffix {n} (p b : Code (n+1)) (clock : Nat) (x : Args n)
 (L : Nat) (absent : ∀ j,L≤j→j<G2420.bits clock→evalCode p (push j x)=0) :
 ∀ k,L≤k→k≤G2420.bits clock→markedStage p b clock x k=markedStage p b clock x L := by
 intro k hk hcap
 induction k with
 | zero =>
   have e:L=0:=by omega
   rw [e]
 | succ k ih =>
   by_cases e:L=k+1
   · rw [e]
   · change evalCode (markedStep p b) (stepArgs (markedStage p b clock x k) k (push clock x))=_
     rw [markedStep_exact,if_pos (absent k (by omega) (by omega))]
     exact ih (by omega) (by omega)

/-- Fully formed output reconstruction from a presence and bit query on
actual bounded physical clock. Marker preserves output length even for
trailing zero payload bits. No existence of these query machines is claimed. -/
theorem marked_output_exact {n} (p b : Code (n+1)) (clock : Term n) (x : Args n)
 (L : Nat) (hL : L≤G2420.bits (evalTerm clock x))
 (present : ∀ j<L,evalCode p (push j x)≠0)
 (absent : ∀ j,L≤j→j<G2420.bits (evalTerm clock x)→evalCode p (push j x)=0)
 (bits : Nat→Bool) (hb : ∀ j<L,evalCode b (push j x)≠0↔bits j=true) :
 evalTerm (markedTerm p b clock) x=2^L+bitPayload bits L := by
 rw [markedTerm_exact,markedStage_suffix p b _ x L absent _ hL le_rfl]
 exact markedStage_prefix p b _ x L hL present bits hb L le_rfl

#print axioms markedTerm_exact
#print axioms marked_output_exact
end
end G2436
