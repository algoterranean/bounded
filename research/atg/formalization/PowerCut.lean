import CanonicalStrings
namespace ATG.PowerCut
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings ATG.TwoSorted Filter
noncomputable section

def row (i m v : NTerm) : NTerm := .add (.mul i (.add m .one)) v

/-- Free numeric indices 0=m, 1=n, 2=b; string index 0=X.
Every represented row value below m has a next value when i<n. -/
def powerCheck : Formula :=
  .and (.le .one (.var 0))
    (.and (.bit (row .zero (.var 0) .one) 0)
      (.allLE (.var 1)
        (.implies (.not (.eq (.var 0) (.var 2)))
          (.allLE (.var 1)
            (.implies (.bit (row (.var 1) (.var 2) (.var 0)) 0)
              (.someLE (.var 2)
                (.and (.eq (.var 0) (.mul (.var 5) (.var 1)))
                  (.bit (row (.add (.var 2) .one) (.var 3) (.var 0)) 0))))))))

theorem coordinate_bound (m n b : Nat) (X : List Bool)
    (h : Eval stdModel (fun j => if j=0 then m else if j=1 then n else b)
      (fun _ => X) powerCheck) : b^n ≤ m := by
  simp [powerCheck,row,Eval,evalTerm,stdModel,push] at h
  have hv : ∀ i ≤ n, b^i ≤ m ∧ rawBit (i*(m+1)+b^i) X := by
    intro i
    induction i with
    | zero => intro _; simpa using And.intro h.1 h.2.1
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hnext := h.2.2 i (by omega) (by omega) (b^i) hp.1 hp.2
      simpa [pow_succ,Nat.mul_comm] using hnext
  exact (hv n le_rfl).1

def table (m n b : Nat) : List Bool :=
  List.ofFn (fun j : Fin ((n+1)*(m+1)) =>
    decide (j.val % (m+1) = b^(j.val/(m+1))))

theorem table_bit (m n b i v : Nat) (hi : i≤n) (hv : v≤m) :
    rawBit (i*(m+1)+v) (table m n b) ↔ v=b^i := by
  have hm : 0 < m+1 := by omega
  have hmod : (i*(m+1)+v)%(m+1) = v := Nat.mul_add_mod_of_lt (by omega)
  have hdiv : (i*(m+1)+v)/(m+1) = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hlen : i*(m+1)+v < (n+1)*(m+1) := by
    calc
      i*(m+1)+v < i*(m+1)+(m+1) := Nat.add_lt_add_left (by omega) _
      _ = (i+1)*(m+1) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (n+1)*(m+1) := Nat.mul_le_mul_right _ (by omega)
  unfold rawBit table
  rw [List.getElem?_ofFn]
  simp [hlen,hmod,hdiv]

theorem standard_power_witness (n b : Nat) (hb : 1 ≤ b) :
    ∃ m : Nat, ∃ X : List Bool, Canon X ∧
      Eval stdModel (fun j => if j=0 then m else if j=1 then n else b)
        (fun _ => X) powerCheck := by
  let m := b^n
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  refine ⟨m,trim (table m n b),trim_canon _,?_⟩
  simp only [powerCheck,row,Eval,evalTerm,stdModel,push]
  simp
  refine ⟨hm, ?_,?_⟩
  · apply (trim_bit _ _).mpr
    simpa using ((table_bit m n b 0 1 (by omega) hm).mpr (by simp))
  · intro i hi hin v hv hbit
    have he := (table_bit m n b i v hi hv).mp ((trim_bit _ _).mp hbit)
    subst v
    have hn' : i+1≤n := by omega
    have hbnd : b^(i+1)≤m := Nat.pow_le_pow_right hb hn'
    have hh := (trim_bit _ _).mpr ((table_bit m n b (i+1) (b^(i+1)) hn' hbnd).mpr rfl)
    simpa [pow_succ,Nat.mul_comm] using And.intro hbnd hh

theorem cut_no_power_witness :
    ¬ ∃ (m : canonicalCut.Num) (X : canonicalCut.Str),
      Eval canonicalCut
        (fun j => if j=0 then m else ⟨ofSeq (fun i => i+2),⟨1,(leM_seq _ _).mpr (Filter.Eventually.of_forall fun i => by simp)⟩⟩)
        (fun _ => X) powerCheck := by
  rintro ⟨m,X,h⟩
  obtain ⟨f,hf⟩ := exists_seq m.val
  obtain ⟨g,hg⟩ := Quotient.exists_rep X.val
  let nr : NR := fun j i => if j=0 then f i else i+2
  let sr : SR := fun _ => g
  have hn : Nrep nr = canonicalInclusion.nImage
      (fun j => if j=0 then m else ⟨ofSeq (fun i => i+2),⟨1,(leM_seq _ _).mpr (Filter.Eventually.of_forall fun i => by simp)⟩⟩) := by
    funext j
    by_cases hj : j=0 <;> simp [Nrep,nr,InitialEmbedding.nImage,canonicalInclusion,hj,hf]
  have hs : Srep sr = canonicalInclusion.sImage (fun _ => X) := by
    funext j
    exact hg
  have hh := (canonical_absoluteness powerCheck _ _).mp h
  rw [← hn,← hs,bounded_los] at hh
  have hb : ∀ᶠ i in (U : Filter Nat), (i+2)^(i+2) ≤ f i :=
    hh.mono fun i hi => coordinate_bound (f i) (i+2) (i+2) (g i) (by
      change Eval stdModel (fun j => if j=0 then f i else i+2) (fun _ => g i) powerCheck at hi
      simpa using hi)
  have hle : leM enormous m.val := hf ▸ (leM_seq _ _).mpr hb
  exact enormous_not_poly (poly_initial m.property hle)

#print axioms table_bit
#print axioms standard_power_witness
#print axioms coordinate_bound
#print axioms cut_no_power_witness
end
end ATG.PowerCut
