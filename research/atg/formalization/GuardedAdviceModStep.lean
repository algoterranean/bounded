import GuardedAdviceSeedModel
import GuardedModProgram

/-! Local bounded comprehension of one new modulo row, and truncation,
without a modulo oracle, full native execution, or any witness search.
These give an alternate direct projected-object prefix family for the
same main terminal statement. -/
namespace ATG.GuardedAdviceModStep
open ATG.TwoSorted ATG.BoundedSelectorEval ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.NonstandardArithmetic
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding ATG.GuardedAdviceSeedModel
open ATG.CoordinateResourcePrograms (Value getN getS getNS getSS numEnv strEnv primeWord primeWord_correct primeWord_canon)
open PaperI.Native PaperI.NativeFormula ATGPaperIIIModSyntax ATGPaperIIIModTheory
open ATG.GuardedPureMod (comp_trim_bit eval_nat_raw)
set_option linter.unusedSimpArgs false
noncomputable section

def nextFormula (q : Nat) : Formula :=
  let u:=free 0
  let t:=free 1
  let old:=mul (succ t) (numeral q)
  let area:=mul (succ (succ t)) (numeral q)
  (or (eq u area)
    (or (and (lt u old) (bit u 1))
      (existsN (numeral q) fun a=>existsN (numeral q) fun b=>
        and (lt a (numeral q)) (and (lt b (numeral q))
          (and (bit (addr q t a) 1)
             (and (eq u (addr q (succ t) b)) (nextRel q t a b))))))) 0

def truncFormula (q : Nat) : Formula :=
  let u:=free 0
  let t:=free 1
  let area:=mul (succ t) (numeral q)
  (or (eq u area) (and (lt u area) (bit u 0))) 0

def nextWord (q t : Nat) (X Z : Bits) : Bits :=
  trim (comp (nextFormula q) (fun _=>t) (fun j=>if j=0 then X else Z) ((t+2)*q+1))

def truncWord (q t : Nat) (Z : Bits) : Bits :=
  trim (comp (truncFormula q) (fun _=>t) (fun _=>Z) ((t+1)*q+1))

theorem nextFormula_sem (q t u : Nat) (X Z : Bits) :
    Eval raw (push u (fun _=>t)) (fun j=>if j=0 then X else Z) (nextFormula q) ↔
      u=(t+2)*q ∨ (u<(t+1)*q ∧ rawBit u Z) ∨
      ∃ a<q,∃ b<q,rawBit (t*q+a) Z ∧ u=(t+1)*q+b ∧ b=(a+ATGPaperIIITrace.bitNat (X.getD t false))%q := by
  change Eval listModel (push u (fun _=>t)) (fun j=>if j=0 then X else Z) (nextFormula q) ↔ _
  simp only [nextFormula,addr,nextRel,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    lt,eq,existsN,imp,bit,PaperI.NativeFormula.not,Eval,evalTerm,listModel,push,free,
    succ,zero,one,mul,add,numeral,eval_natTerm_expanded,rawBit,List.getD_eq_getElem?_getD]
  simp only [Nat.reduceAdd,Nat.one_ne_zero,Nat.add_sub_cancel_left,if_true,if_false]
  change (u=(t+2)*q ∨ (u≤(t+1)*q ∧ u≠(t+1)*q) ∧ rawBit u Z ∨
    ∃ a≤q,∃ b≤q,(a≤q ∧ a≠q) ∧ (b≤q ∧ b≠q) ∧ rawBit (t*q+a) Z ∧
      u=(t+1)*q+b ∧
      ((X.getD t false=true→ ((a+1≤q ∧ a+1≠q) ∧ b=a+1) ∨ (a+1=q ∧ b=0)) ∧
        (¬X.getD t false=true→b=a))) ↔ _
  constructor
  · rintro (h|h|⟨a,ha,b,hb,ha',hb',hbit,he,hnext⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by omega,h.2⟩)
    · have ha'' : a<q := by omega
      have hb'' : b<q := by omega
      refine Or.inr (Or.inr ⟨a,ha'',b,hb'',hbit,he,?_⟩)
      apply (nextRel_arith q a b (X.getD t false) (by omega) ha'').mp
      constructor
      · intro hx
        rcases hnext.1 hx with h|h
        · exact Or.inl ⟨by omega,h.2⟩
        · exact Or.inr h
      · exact hnext.2
  · rintro (h|h|⟨a,ha,b,hb,hbit,he,hnext⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨⟨by omega,by omega⟩,h.2⟩)
    · refine Or.inr (Or.inr ⟨a,ha.le,b,hb.le,⟨ha.le,ha.ne⟩,⟨hb.le,hb.ne⟩,hbit,he,?_⟩)
      have hn := (nextRel_arith q a b (X.getD t false) (by omega) ha).mpr hnext
      constructor
      · intro hx
        rcases hn.1 hx with h|h
        · exact Or.inl ⟨⟨h.1.le,h.1.ne⟩,h.2⟩
        · exact Or.inr h
      · exact hn.2

theorem truncFormula_sem (q t u : Nat) (Z : Bits) :
    Eval raw (push u (fun _=>t)) (fun _=>Z) (truncFormula q) ↔
      u=(t+1)*q ∨ (u<(t+1)*q ∧ rawBit u Z) := by
  change Eval listModel (push u (fun _=>t)) (fun _=>Z) (truncFormula q) ↔ _
  simp [truncFormula,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    lt,eq,bit,PaperI.NativeFormula.not,Eval,evalTerm,listModel,push,free,
    succ,zero,one,mul,add,numeral,eval_natTerm_expanded,rawBit,Nat.lt_iff_le_and_ne,List.getD_eq_getElem?_getD]

theorem nextWord_bit (q t u : Nat) (X Z : Bits) (hu : u<(t+2)*q+1) :
    rawBit u (nextWord q t X Z) ↔
      u=(t+2)*q ∨ (u<(t+1)*q ∧ rawBit u Z) ∨
      ∃ a<q,∃ b<q,rawBit (t*q+a) Z ∧ u=(t+1)*q+b ∧ b=(a+ATGPaperIIITrace.bitNat (X.getD t false))%q :=
  (comp_trim_bit _ _ _ _ _ hu).trans (nextFormula_sem q t u X Z)

theorem truncWord_bit (q t u : Nat) (Z : Bits) (hu : u<(t+1)*q+1) :
    rawBit u (truncWord q t Z) ↔ u=(t+1)*q ∨ (u<(t+1)*q ∧ rawBit u Z) :=
  (comp_trim_bit _ _ _ _ _ hu).trans (truncFormula_sem q t u Z)

theorem nextWord_length (q t : Nat) (X Z : Bits) :
    (nextWord q t X Z).length=(t+2)*q+1 := by
  have htop := (nextWord_bit q t ((t+2)*q) X Z (by omega)).mpr (Or.inl rfl)
  have hlen := (trim_length (comp (nextFormula q) (fun _=>t) (fun j=>if j=0 then X else Z) ((t+2)*q+1))).trans_eq
    (comp_length _ _ _ _)
  have hb := rawBit_lt htop
  unfold nextWord at hb ⊢
  omega

theorem truncWord_length (q t : Nat) (Z : Bits) :
    (truncWord q t Z).length=(t+1)*q+1 := by
  have htop := (truncWord_bit q t ((t+1)*q) Z (by omega)).mpr (Or.inl rfl)
  have hlen := (trim_length (comp (truncFormula q) (fun _=>t) (fun _=>Z) ((t+1)*q+1))).trans_eq
    (comp_length _ _ _ _)
  have hb := rawBit_lt htop
  unfold truncWord at hb ⊢
  omega

theorem truncWord_correct {q t s : Nat} {X Z : Bits} (hq : 0<q) (ht : t≤s)
    (h : ModLocal q s X Z) : ModLocal q t X (truncWord q t Z) := by
  have hbit (u : Nat) (hu : u<(t+1)*q) :
      rawBit u (truncWord q t Z) ↔ rawBit u Z := by
    rw [truncWord_bit _ _ _ _ (by omega)]
    simp [hu,show u≠(t+1)*q by omega]
  have hrow (i a : Nat) (hi : i≤t) (ha : a<q) :
      bitAt (truncWord q t Z) (i*q+a) ↔ bitAt Z (i*q+a) := by
    have hh : i*q+a<(t+1)*q := by
      have hm:=Nat.mul_le_mul_right q hi
      rw [Nat.add_mul,Nat.one_mul];omega
    exact hbit _ hh
  refine ⟨truncWord_length _ _ _,(truncWord_bit _ _ _ _ (by omega)).mpr (Or.inl rfl),
    ?_,?_,?_⟩
  · simpa using (hrow 0 0 (by omega) hq).mpr (by simpa using h.2.2.1)
  · intro i hi
    obtain ⟨a,ha,hrow'⟩ := h.2.2.2.1 i (hi.trans ht)
    exact ⟨a,ha,fun z hz=>(hrow i z hi hz).trans (hrow' z hz)⟩
  · intro i hi a ha b hb h1 h2
    exact h.2.2.2.2 i (by omega) a ha b hb ((hrow i a (by omega) ha).mp h1)
      ((hrow (i+1) b (by omega) hb).mp h2)

theorem nextWord_correct {q t : Nat} {X Z : Bits} (hq : 0<q)
    (h : ModLocal q t X Z) : ModLocal q (t+1) X (nextWord q t X Z) := by
  obtain ⟨a,ha,hA⟩ := h.2.2.2.1 t le_rfl
  let b:=(a+ATGPaperIIITrace.bitNat (X.getD t false))%q
  have hb : b<q := Nat.mod_lt _ hq
  have hcopy (i z : Nat) (hi : i≤t) (hz : z<q) :
      bitAt (nextWord q t X Z) (i*q+z) ↔ bitAt Z (i*q+z) := by
    have hlt : i*q+z<(t+1)*q := by
      have hh:=Nat.mul_le_mul_right q hi
      rw [Nat.add_mul,Nat.one_mul];omega
    have harea : (t+1)*q≤(t+2)*q := Nat.mul_le_mul_right _ (by omega)
    rw [show bitAt (nextWord q t X Z) (i*q+z) ↔ rawBit (i*q+z) (nextWord q t X Z) from Iff.rfl]
    rw [nextWord_bit _ _ _ _ _ (by omega)]
    constructor
    · rintro (h|h|⟨a',ha',b',hb',_,he,_⟩)
      · omega
      · exact h.2
      · omega
    · intro hz; exact Or.inr (Or.inl ⟨hlt,hz⟩)
  have hlast (z : Nat) (hz : z<q) :
      bitAt (nextWord q t X Z) ((t+1)*q+z) ↔ b=z := by
    have harea : (t+2)*q=(t+1)*q+q := by ring
    rw [show bitAt _ _ ↔ rawBit ((t+1)*q+z) (nextWord q t X Z) from Iff.rfl]
    rw [nextWord_bit _ _ _ _ _ (by omega)]
    constructor
    · rintro (he|he|⟨a',ha',b',hb',haBit,he,hupd⟩)
      · omega
      · omega
      · have he0 : a=a' := (hA a' ha').mp haBit
        have he1 : b'=z := by omega
        subst a'; subst b'; exact hupd.symm
    · intro he
      exact Or.inr (Or.inr ⟨a,ha,z,hz,(hA a ha).mpr rfl,rfl,he.symm⟩)
  refine ⟨nextWord_length _ _ _ _,(nextWord_bit _ _ ((t+2)*q) _ _ (by omega)).mpr (Or.inl rfl),
    ?_,?_,?_⟩
  · simpa using (hcopy 0 0 (by omega) hq).mpr (by simpa using h.2.2.1)
  · intro i hi
    by_cases hle:i≤t
    · obtain ⟨a',ha',hr⟩ := h.2.2.2.1 i hle
      exact ⟨a',ha',fun z hz=>(hcopy i z hle hz).trans (hr z hz)⟩
    · have he:i=t+1 := by omega
      subst i; exact ⟨b,hb,hlast⟩
  · intro i hi a' ha' b' hb' haBit hbBit
    by_cases hlt:i<t
    · exact h.2.2.2.2 i hlt a' ha' b' hb'
        ((hcopy i a' (by omega) ha').mp haBit)
        ((hcopy (i+1) b' (by omega) hb').mp hbBit)
    · have he:i=t := by omega
      subst i
      have hae := (hA a' ha').mp ((hcopy t a' le_rfl ha').mp haBit)
      have hbe := (hlast b' hb').mp hbBit
      rw [←hae,←hbe]

#print axioms nextFormula_sem
#print axioms truncFormula_sem
#print axioms nextWord_bit
#print axioms truncWord_bit
#print axioms nextWord_length
#print axioms truncWord_length
#print axioms truncWord_correct
#print axioms nextWord_correct
end
end ATG.GuardedAdviceModStep
