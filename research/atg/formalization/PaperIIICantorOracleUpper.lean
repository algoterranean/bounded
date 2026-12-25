import PaperIIICantorRelativeRec
import PaperIIICantorRationalQueries

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open scoped Computability
noncomputable section
set_option maxHeartbeats 3000000

def bit (P:Prop) : Nat := by classical exact if P then 1 else 0
theorem bit_one (P:Prop) : bit P=1 ↔ P := by classical simp [bit]
theorem bit_zero (P:Prop) : bit P=0 ↔ ¬P := by classical simp [bit]
theorem bit_mul (P Q:Prop) : bit P*bit Q=bit (P∧Q) := by
  classical
  by_cases h:P <;> by_cases j:Q <;> simp [bit,h,j]

def oracleFamily (S:Set Nat) : OracleFamily := {setOracle S,haltingOracle}
theorem rel_selection (S:Set Nat) : Rel (oracleFamily S) (fun n=>bit (n∈S)) := by
  apply rel_oracle
  change setOracle S∈oracleFamily S
  simp [oracleFamily]
theorem rel_halting (S:Set Nat) : Rel (oracleFamily S) (fun n=>bit (n∈haltingSet)) := by
  apply rel_oracle
  change haltingOracle∈oracleFamily S
  simp [oracleFamily]

def pointQuery (C:Nat.Partrec.Code) (r:BoxCode) (z:Nat) : Nat :=
  Nat.pair (Encodable.encode C) (Encodable.encode (r,godelFull (decodeFull z)))

def pointBit (C:Nat.Partrec.Code) (r:BoxCode) (z:Nat) : Nat :=
  bit (pointQuery C r z∈haltingSet)

theorem pointQuery_prim (C:Nat.Partrec.Code) : Primrec₂ (pointQuery C) :=
  Primrec₂.natPair.comp (Primrec.const _) (Primrec.encode.comp
    (Primrec.fst.pair (canonFullCode_prim.comp Primrec.snd)))

theorem pointBit_rel (S:Set Nat) (C:Nat.Partrec.Code)
    {r:Nat→BoxCode} {z:Nat→Nat} (hr:Primrec r) (hz:Primrec z) :
    Rel (oracleFamily S) (fun n=>pointBit C (r n) (z n)) :=
  rel_comp (rel_halting S) (rel_prim _ ((pointQuery_prim C).comp hr hz))

theorem pointBit_exact (p q:Nat) (C:Nat.Partrec.Code)
    (hC:∀ r,validBox r→∀ z,
      Nat.pair (Encodable.encode C) (Encodable.encode (r,godelFull z)) ∈ haltingSet ↔
      mixedPointTheory p q (rationalPoint r) z)
    (r:BoxCode) (hr:validBox r) (z:Nat) :
    pointBit C r z=bit (mixedPointTheory p q (rationalPoint r) (decodeFull z)) := by
  have h:=hC r hr (decodeFull z)
  unfold pointBit pointQuery
  rw [show (Nat.pair (Encodable.encode C) (Encodable.encode (r,godelFull (decodeFull z)))∈haltingSet) =
    mixedPointTheory p q (rationalPoint r) (decodeFull z) from propext h]

def endpointsBit (C:Nat.Partrec.Code) (z:Nat) : Nat :=
  pointBit C limitBox z * pointBit C otherBox z

theorem endpointsBit_rel (S:Set Nat) (C:Nat.Partrec.Code) :
    Rel (oracleFamily S) (endpointsBit C) :=
  rel_binary (pointBit_rel S C (Primrec.const limitBox) Primrec.id)
    (pointBit_rel S C (Primrec.const otherBox) Primrec.id) Primrec.nat_mul

/-- Zero iff an endpoint excludes the formula or the conservative
rectangle proves it. -/
def tailStop (C:Nat.Partrec.Code) (x:Nat) : Nat :=
  endpointsBit C x.unpair.1 * (1-pointBit C (conservativeBox x.unpair.2) x.unpair.1)

theorem tailStop_rel (S:Set Nat) (C:Nat.Partrec.Code) :
    Rel (oracleFamily S) (tailStop C) :=
  rel_binary (rel_comp (endpointsBit_rel S C)
    (rel_prim _ (Primrec.fst.comp Primrec.unpair)))
    (rel_binary (rel_prim _ (Primrec.const 1))
      (pointBit_rel S C (conservativeBox_prim.comp (Primrec.snd.comp Primrec.unpair))
        (Primrec.fst.comp Primrec.unpair)) Primrec.nat_sub) Primrec.nat_mul

theorem endpoint_tail_search (p q:Nat) (C:Nat.Partrec.Code)
    (hC:∀ r,validBox r→∀ z,
      Nat.pair (Encodable.encode C) (Encodable.encode (r,godelFull z)) ∈ haltingSet ↔
      mixedPointTheory p q (rationalPoint r) z) :
    ∀ z,∃ n,tailStop C (Nat.pair z n)=0 := by
  intro z
  unfold tailStop
  simp only [Nat.unpair_pair]
  by_cases he:endpointsBit C z=0
  · exact ⟨0,by simp [he]⟩
  · have h₀ : mixedPointTheory p q (rationalPoint limitBox) (decodeFull z) := by
      by_contra hn
      apply he
      unfold endpointsBit
      rw [pointBit_exact p q C hC _ limitBox_valid, (bit_zero _).mpr hn]
      simp
    obtain ⟨N,hN⟩:=conservativeBox_exists p q _ h₀
    refine ⟨N,?_⟩
    rw [pointBit_exact p q C hC _ (conservativeBox_valid N),(bit_one _).mpr hN]
    simp

def prefixBit (S:Set Nat) (C:Nat.Partrec.Code) (z n:Nat) : Nat :=
  1-bit (n∈S)*(1-pointBit C (indexBox n) z)

def foldPrefixBit (S:Set Nat) (C:Nat.Partrec.Code) (z N:Nat) : Nat :=
  N.rec 1 (fun n b=>b*prefixBit S C z n)

theorem prefixBit_rel (S:Set Nat) (C:Nat.Partrec.Code) :
    Rel (oracleFamily S) (fun x=>prefixBit S C x.unpair.1 x.unpair.2) := by
  unfold prefixBit
  exact rel_binary (F:=Nat.sub) (rel_prim _ (Primrec.const 1))
    (rel_binary (rel_comp (rel_selection S) (rel_prim _ (Primrec.snd.comp Primrec.unpair)))
      (rel_binary (rel_prim _ (Primrec.const 1))
        (pointBit_rel S C (indexBox_prim.comp (Primrec.snd.comp Primrec.unpair))
          (Primrec.fst.comp Primrec.unpair)) Primrec.nat_sub) Primrec.nat_mul) Primrec.nat_sub

theorem foldPrefixBit_rel (S:Set Nat) (C:Nat.Partrec.Code) :
    Rel (oracleFamily S) (fun x=>foldPrefixBit S C x.unpair.1 x.unpair.2) := by
  have h₁:=rel_comp (prefixBit_rel S C)
    (rel_prim (oracleFamily S) (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))))
  have h₂:=rel_prim (oracleFamily S)
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have h:=rel_prec (rel_prim (oracleFamily S) (Primrec.const 1))
    (rel_binary h₂ h₁ Primrec.nat_mul)
  convert h using 1
  funext x
  simp only [foldPrefixBit,Function.comp_def,Nat.unpair_pair]

theorem prefixBit_exact (p q:Nat) (S:Set Nat) (C:Nat.Partrec.Code)
    (hC:∀ r,validBox r→∀ z,
      Nat.pair (Encodable.encode C) (Encodable.encode (r,godelFull z)) ∈ haltingSet ↔
      mixedPointTheory p q (rationalPoint r) z) (z n:Nat) :
    prefixBit S C z n =
      bit (n∈S → mixedPointTheory p q (rationalPoint (indexBox n)) (decodeFull z)) := by
  rw [prefixBit,pointBit_exact p q C hC _ (indexBox_valid n)]
  classical
  by_cases hs:n∈S <;> by_cases ht:mixedPointTheory p q (rationalPoint (indexBox n)) (decodeFull z) <;>
    simp [bit,hs,ht]

theorem foldPrefixBit_exact (p q:Nat) (S:Set Nat) (C:Nat.Partrec.Code)
    (hC:∀ r,validBox r→∀ z,
      Nat.pair (Encodable.encode C) (Encodable.encode (r,godelFull z)) ∈ haltingSet ↔
      mixedPointTheory p q (rationalPoint r) z) (z N:Nat) :
    foldPrefixBit S C z N =
      bit (∀ n<N,n∈S → mixedPointTheory p q (rationalPoint (indexBox n)) (decodeFull z)) := by
  induction N with
  | zero=>simp [foldPrefixBit,bit]
  | succ N ih=>
    change foldPrefixBit S C z N * prefixBit S C z N = _
    rw [ih,prefixBit_exact p q S C hC,bit_mul]
    congr 1
    exact propext ⟨fun h n hn=>by
      by_cases hlt:n<N
      · exact h.1 n hlt
      · have : n=N:=by omega
        subst n
        exact h.2,
      fun h=>⟨fun n hn=>h n (by omega),h N (by omega)⟩⟩

theorem canonicalCode_bit_prim : Primrec (fun z:Nat=>bit (godelFull (decodeFull z)=z)) := by
  have hp := Primrec.ite (Primrec.eq.comp canonFullCode_prim Primrec.id) (Primrec.const (1:Nat)) (Primrec.const 0)
  apply hp.of_eq
  intro z
  classical
  by_cases h:godelFull (decodeFull z)=z <;> simp [bit,canonFullCode_exact,h]

theorem actualTheoremCodes_decode (T:Theory) (z:Nat) :
    z∈actualTheoremCodes T ↔ godelFull (decodeFull z)=z ∧ T (decodeFull z) := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    simp [decodeFull_godel,hw]
  · rintro ⟨h,ht⟩
    exact ⟨decodeFull z,ht,h.symm⟩

/-- Full actual theorem set computable relative to the selection and the
ordinary halting oracle, with explicit partial-recursive derivation. -/
theorem cantorFiber_theorem_upper (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) : RecursiveIn (oracleFamily S) (theoremOracle (cantorFiberTheory p q S)) := by
  obtain ⟨C,hC⟩:=rationalPoint_halting_query p q
  obtain ⟨N,hNr,hN⟩:=rel_mu (tailStop_rel S C) (endpoint_tail_search p q C hC)
  have hFold := rel_comp (foldPrefixBit_rel S C) (rel_pair (rel_prim _ Primrec.id) hNr)
  have hFull := rel_binary (rel_prim _ canonicalCode_bit_prim)
    (rel_binary (endpointsBit_rel S C) hFold Primrec.nat_mul) Primrec.nat_mul
  have hEq : (fun z=>bit (godelFull (decodeFull z)=z) *
      (endpointsBit C z * foldPrefixBit S C z (N z))) =
      (fun z=>bit (z∈actualTheoremCodes (cantorFiberTheory p q S))) := by
    funext z
    simp only [endpointsBit,pointBit_exact p q C hC _ limitBox_valid,
      pointBit_exact p q C hC _ otherBox_valid,foldPrefixBit_exact p q S C hC,bit_mul]
    rw [actualTheoremCodes_decode]
    congr 1
    apply propext
    constructor
    · rintro ⟨hc,⟨hlo,hhi⟩,hpre⟩
      refine ⟨hc,(cantorFiber_finite_query p q S _).mpr ⟨limitBox_point ▸ hlo,
        otherBox_point ▸ hhi,N z,?_,?_⟩⟩
      · have hstop:=hN z
        simp only [tailStop,Nat.unpair_pair,endpointsBit,pointBit_exact p q C hC _ limitBox_valid,
          pointBit_exact p q C hC _ otherBox_valid,(bit_one _).mpr hlo,(bit_one _).mpr hhi,one_mul] at hstop
        have hpt : mixedPointTheory p q (rationalPoint (conservativeBox (N z))) (decodeFull z) := by
          rw [pointBit_exact p q C hC _ (conservativeBox_valid (N z))] at hstop
          by_contra h
          simp [(bit_zero _).mpr h] at hstop
        intro n hn
        exact indexBox_point n ▸ conservativeBox_persists p q hpq _ _ _ hn hpt
      · intro n hn hns
        exact indexBox_point n ▸ hpre n hn hns
    · rintro ⟨hc,h⟩
      exact ⟨hc,⟨limitBox_point.symm ▸ h _ (cantorFiber_endpoint_lo S),
        otherBox_point.symm ▸ h _ (cantorFiber_endpoint_hi S)⟩,
        fun n _ hs=>indexBox_point n |>.symm ▸ h _ ((cantorFiber_point S n).mpr hs)⟩
  have hr : Rel (oracleFamily S) (fun z=>bit (z∈actualTheoremCodes (cantorFiberTheory p q S))) := by
    have hFull' : Rel (oracleFamily S) (fun z=>bit (godelFull (decodeFull z)=z) *
      (endpointsBit C z * foldPrefixBit S C z (N z))) := by
      convert hFull using 1
      funext z
      simp [Nat.unpair_pair,Function.comp_def]
    exact hEq ▸ hFull'
  exact hr

#print axioms rel_selection
#print axioms rel_halting
#print axioms pointQuery_prim
#print axioms pointBit_rel
#print axioms pointBit_exact
#print axioms endpoint_tail_search
#print axioms prefixBit_rel
#print axioms foldPrefixBit_rel
#print axioms prefixBit_exact
#print axioms foldPrefixBit_exact
#print axioms canonicalCode_bit_prim
#print axioms actualTheoremCodes_decode
#print axioms cantorFiber_theorem_upper
end
end ATG.GuardedResourcePrograms
