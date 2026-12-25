import PaperIVLocalRootBinary1080

/-! Normalization does not discard any actual homogeneous point of the
specified tame family: every denominator is nonzero, every numerator ratio
is uniquely determined by the first root, and all such roots have the
same-modulus literal binary field certificate. -/
namespace ATG.PaperIVLocal1080
open ATG.BilinearPath ATG.PaperIVLocal1077 ATG.PaperIVLocal1078
open ATG.PaperIVLocal1079 ATG.FivePowerQuotient Polynomial
open ATG.BinaryPVFOL ATG.BinaryPVCompositional ATG.BinaryPVConcreteBridge ATG.BinaryPVCut
open ATG.CanonicalStrings ATG.NonstandardStrings
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

variable {K : Type*} [Field K]

theorem three_normalizes (n : Nat) (a : K) (ha : a≠0) (x y : Nat→Line K)
    (he : ∀ i≤n,copyRow (x i) (y i))
    (hr : ∀ i<n,threeRow (x i) (y i) (x (i+1)))
    (ht : lastRow (x n) (y n) a) :
    let r := (x 0).u/(x 0).v
    r^(2^(n+1))=a ∧ ∀ i≤n, (x i).v≠0 ∧ (y i).v≠0 ∧
      (x i).u/(x i).v=r^(2^i) ∧ (y i).u/(y i).v=r^(2^i) := by
  let r := (x 0).u/(x 0).v
  have hlink (i : Nat) : Link (x i) (squarePlane (x i)) := square_link _
  have hbridge (i : Nat) (hi : i<n) : Bridge (squarePlane (x i)) (x (i+1)) :=
    three_to_bridge _ _ _ (he i (Nat.le_of_lt hi)) (hr i hi)
  have hlast := three_to_last (x n) (y n) a (he n le_rfl) ht
  have endv := (terminal_chart (x n) (squarePlane (x n)) (hlink n) a ha hlast).2
  have forward : ∀ k i : Nat, i+k≤n → (x i).v=0 → (x (i+k)).v=0 := by
    intro k
    induction k with
    | zero => intro i hi hz; simpa using hz
    | succ k ih =>
      intro i hi hz
      have hprev : i+k≤n := by omega
      have hlt : i+k<n := by omega
      have ht := ih i hprev hz
      exact (bridge_v_zero_iff (x (i+k)) (x (i+k+1)) (squarePlane (x (i+k)))
        (hlink _) (hbridge _ hlt)).mp ht
  have allv (i : Nat) (hi : i≤n) : (x i).v≠0 := by
    intro hz
    have hh := forward (n-i) i (by omega) hz
    rw [show i+(n-i)=n by omega] at hh
    exact endv hh
  have hstep (i : Nat) (hi : i<n) :
      (x (i+1)).u/(x (i+1)).v=((x i).u/(x i).v)^2 :=
    bridge_ratio (x i) (x (i+1)) (squarePlane (x i)) (hlink i)
      (hbridge i hi) (allv i (Nat.le_of_lt hi))
  have hterm := terminal_ratio (x n) (squarePlane (x n)) (hlink n) a ha hlast
  refine ⟨terminal_tower (fun i=>(x i).u/(x i).v) n a hstep hterm,?_⟩
  intro i hi
  have hc : (x i).u/(x i).v = r^(2^i) :=
    chain_power (fun k=>(x k).u/(x k).v) i (fun j hj=>hstep j (lt_of_lt_of_le hj hi))
  obtain ⟨t,ht,hu,hv⟩ := collinear_scale (x i) (y i) (he i hi)
  have hyv : (y i).v≠0 := by rw [hv]; exact mul_ne_zero ht (allv i hi)
  have hyx : (y i).u/(y i).v=(x i).u/(x i).v := by
    rw [hu,hv]
    field_simp
  exact ⟨allv i hi,hyv,hc,hyx.trans hc⟩

/-- Every supplied actual homogeneous point in any genuine F5 quotient
field has an exact standard binary certificate for its normalized root,
without changing that modulus or that root. -/
theorem homogeneous_point_binary_certificate (N : Nat) {f : F5[X]}
    (hf : f.Monic) (hi : Irreducible f) [Fact (Irreducible f)]
    (x y : Nat→Line (AdjoinRoot f))
    (he : ∀ i≤N.size,copyRow (x i) (y i))
    (hr : ∀ i<N.size,threeRow (x i) (y i) (x (i+1)))
    (ht : lastRow (x N.size) (y N.size) 2) :
    ∃ D W P : Nat, D.size=f.natDegree ∧
      Holds standardStructure ![W,P,D,N] FieldBody ∧
      flatModulus D.size W.bits=f ∧
      AdjoinRoot.mk f (flatU D.size W.bits 0)=(x 0).u/(x 0).v := by
  letI : CharP (AdjoinRoot f) 5 :=
    charP_of_injective_algebraMap (algebraMap F5 (AdjoinRoot f)).injective 5
  have h2 := (ATG.FivePowerPath.characteristic_five_constants (AdjoinRoot f)).1
  have hn := three_normalizes N.size 2 h2 x y he hr ht
  exact (every_root_binary_field_iff N hf hi ((x 0).u/(x 0).v)).mp hn.1

/-- All original homogeneous factors, not only the first root, are
preserved projectively: the literal stored coordinate rows decode to
every original normalized numerator and both verified unit pivots. -/
theorem homogeneous_point_binary_exact (N : Nat) {f : F5[X]}
    (hf : f.Monic) (hi : Irreducible f) [Fact (Irreducible f)]
    (x y : Nat→Line (AdjoinRoot f))
    (he : ∀ i≤N.size,copyRow (x i) (y i))
    (hr : ∀ i<N.size,threeRow (x i) (y i) (x (i+1)))
    (ht : lastRow (x N.size) (y N.size) 2) :
    ∃ D W P : Nat, D.size=f.natDegree ∧
      Holds standardStructure ![W,P,D,N] FieldBody ∧ flatModulus D.size W.bits=f ∧
      ∀ i≤N.size,
        AdjoinRoot.mk f (flatU D.size W.bits i)=(x i).u/(x i).v ∧
        AdjoinRoot.mk f (flatU D.size P.bits i)=(y i).u/(y i).v ∧
        flatPivot D.size P.bits 1 i=1 ∧ flatPivot D.size P.bits 2 i=1 := by
  letI : CharP (AdjoinRoot f) 5 :=
    charP_of_injective_algebraMap (algebraMap F5 (AdjoinRoot f)).injective 5
  have h2 := (ATG.FivePowerPath.characteristic_five_constants (AdjoinRoot f)).1
  have hn := three_normalizes N.size 2 h2 x y he hr ht
  let r := (x 0).u/(x 0).v
  let n := N.size
  let d := f.natDegree
  obtain ⟨X,Y,hg,hm,hu⟩ := every_root_flat_record hf hi.natDegree_pos n r hn.1
  let W := decodeBits (trim X)
  let P := decodeBits (trim Y)
  have hW : W.bits=trim X := decode_canon_bits _ (trim_canon _)
  have hP : P.bits=trim Y := decode_canon_bits _ (trim_canon _)
  obtain ⟨D,hD⟩ := stdSize_onto d
  have hm' : flatModulus D.size W.bits=f := by rw [hD,hW,trim_flatModulus hg.1,hm]
  have hg' : GeoCheck N.size D.size W.bits P.bits := by
    rw [hD,hW,hP]
    exact (geo_trim _ _ _ _).mpr hg
  refine ⟨D,W,P,hD,(field_body_standard N D W P).mpr ⟨hg',by rw [hm'];exact hi⟩,hm',?_⟩
  intro i hii
  obtain ⟨_,_,hx,hy⟩ := hn.2 i hii
  refine ⟨?_ ,?_ ,decoded_pivots hg' hii (Or.inl rfl),decoded_pivots hg' hii (Or.inr rfl)⟩
  · rw [hD,hW,trim_flatU hg.1 (by omega : i≤n+1),hu i (by omega)]
    exact hx.symm
  · rw [←decoded_copy hg' hii,hD,hW,trim_flatU hg.1 (by omega : i≤n+1),hu i (by omega)]
    exact hy.symm

#print axioms three_normalizes
#print axioms homogeneous_point_binary_certificate
#print axioms homogeneous_point_binary_exact
end
end ATG.PaperIVLocal1080
