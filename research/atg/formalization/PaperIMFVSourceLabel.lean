import PaperIMFVPathArithmetic

/-! The AND/OR label depends only on the literal address and valid
residue-slot digits. No witness array, recursive count, or input bit
appears in this source label. -/
namespace PaperI.MFV
open PaperI.Native
noncomputable section
set_option maxHeartbeats 2000000

theorem heapAddr_suffix_digit (p r : List Bool) (e : Nat) (he:e+2≤r.length) :
    heapAddr (p++r)/2^e%4=heapAddr r/2^e%4 := by
  have hb:1≤heapAddr p := (Nat.one_le_two_pow).trans (heapAddr_bounds p).1
  have hr:2^r.length≤heapAddr r := (heapAddr_bounds r).1
  have hpow:2^r.length=2^e*4*2^(r.length-e-2) := by
    calc
      _=2^(e+2+(r.length-e-2)) := congrArg (fun z:Nat=>2^z) (by omega)
      _=_ := by rw [pow_add,pow_add];norm_num
  let a:=(heapAddr p-1)*2^(r.length-e-2)
  have hx:heapAddr (p++r)=2^e*(4*a)+heapAddr r := by
    rw [heapAddr_append_paths]
    unfold pathNumber a
    have haux:heapAddr p*2^r.length=(heapAddr p-1)*2^r.length+2^r.length := by
      have hh:heapAddr p=heapAddr p-1+1 := by omega
      calc
        _=(heapAddr p-1+1)*2^r.length := congrArg (fun x=>x*2^r.length) hh
        _=_ := by ring
    rw [haux]
    have haux2:2^r.length+(heapAddr r-2^r.length)=heapAddr r := by omega
    rw [Nat.add_assoc,haux2,hpow]
    ring
  rw [hx,Nat.mul_add_div (Nat.two_pow_pos e),Nat.mul_add_mod]

theorem uniform_label (h : Nat) (b : Bool) (p : List Bool) : nodeLabel (uniform h b) p=false := by
  induction h generalizing p with
  | zero=>cases p <;> rfl
  | succ h ih=>cases p with
    | nil=>rfl
    | cons c p=>cases c <;> exact ih p

theorem label_gate_cons {h : Nat} (b : Bool) (L R : Perfect h) (c : Bool) (p : List Bool) :
    nodeLabel (.gate b L R) (c::p)=if c then nodeLabel R p else nodeLabel L p := by
  cases c <;> rfl

def residueLabelTest (q : Nat) (p : List Bool) : Prop :=
  ∃ u, p.length=3*u+2∧∀ i≤u,heapAddr p/2^(3*i)%4<q

theorem residueLabelTest_two (q : Nat) (a b : Bool) :
    residueLabelTest q [a,b]↔branchNum a b<q := by
  unfold residueLabelTest
  constructor
  · rintro ⟨u,hu,h⟩
    have h0:=h 0 (Nat.zero_le u)
    simp only [Nat.mul_zero,pow_zero,Nat.div_one] at h0
    have he:heapAddr [a,b]%4=branchNum a b := heapAddr_two [] a b
    rwa [he] at h0
  · intro hb
    refine ⟨0,rfl,?_⟩
    intro i hi
    have he:i=0 := by omega
    subst i
    simp only [Nat.mul_zero,pow_zero,Nat.div_one]
    have he:heapAddr [a,b]%4=branchNum a b := heapAddr_two [] a b
    rwa [he]

theorem residueLabelTest_cons (q : Nat) (a b c : Bool) (p : List Bool) :
    residueLabelTest q ([a,b,c]++p)↔branchNum a b<q∧residueLabelTest q p := by
  unfold residueLabelTest
  constructor
  · rintro ⟨u,hu,hh⟩
    have hp:p.length=3*(u-1)+2 := by simp at hu;omega
    have hu0:0<u := by simp at hu;omega
    have he:3*u=p.length+1 := by omega
    have ht:=hh u (Nat.le_refl _)
    rw [he,pow_succ,←Nat.div_div_eq_div_mul,
      heapAddr_quotient] at ht
    have ht':heapAddr [a,b,c]/2%4=branchNum a b := by cases a <;> cases b <;> cases c <;> decide
    rw [ht'] at ht
    refine ⟨ht,u-1,hp,?_⟩
    intro i hi
    have hD:=hh i (by omega)
    rwa [heapAddr_suffix_digit _ p (3*i) (by omega)] at hD
  · rintro ⟨ha,u,hu,hh⟩
    refine ⟨u+1,by simp;omega,?_⟩
    intro i hi
    by_cases he:i≤u
    · rw [heapAddr_suffix_digit _ p (3*i) (by omega)]
      exact hh i he
    · have hI:i=u+1 := by omega
      subst i
      have he':3*(u+1)=p.length+1 := by omega
      rw [he',pow_succ,←Nat.div_div_eq_div_mul,heapAddr_quotient]
      have ht':heapAddr [a,b,c]/2%4=branchNum a b := by cases a <;> cases b <;> cases c <;> decide
      rwa [ht']

theorem residueLabel_exact (q : Nat) (X : Bits) (j h l k : Nat) (p : List Bool)
    (hp:p.length≤3*h) : nodeLabel (residueTree q X j h l k) p=true↔residueLabelTest q p := by
  induction h generalizing l k p with
  | zero=>
    have hnil:p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    simp [residueTree,nodeLabel,descend,residueLabelTest]
  | succ h ih=>
    let S:=residueSlot q X j h l k
    have htree:residueTree q X j (h+1) l k=.gate false (.gate false (S 0) (S 1)) (.gate false (S 2) (S 3)) := rfl
    rw [htree]
    cases p with
    | nil=>simp [nodeLabel,descend,residueLabelTest]
    | cons a p=>
      rw [label_gate_cons]
      cases p with
      | nil=>cases a <;> simp [nodeLabel,descend,residueLabelTest] <;> omega
      | cons b p=>
        have he:(if a then nodeLabel (.gate false (S 2) (S 3)) (b::p) else nodeLabel (.gate false (S 0) (S 1)) (b::p))=
            nodeLabel (S (branchNum a b)) p := by
          rw [label_gate_cons,label_gate_cons]
          cases a <;> cases b <;> rfl
        rw [he]
        cases p with
        | nil=>
          rw [show a::b::([]:List Bool)=[a,b] by rfl,residueLabelTest_two]
          unfold S residueSlot
          split
          · simp [nodeLabel,descend];assumption
          · simp [uniform_label];simp_all
        | cons c p=>
          rw [show a::b::c::p=[a,b,c]++p by rfl,residueLabelTest_cons]
          unfold S residueSlot
          split
          · rename_i hr
            rw [label_gate_cons]
            have hh:p.length≤3*h := by simp at hp;omega
            cases c <;> simp [ih _ _ _ hh,hr]
          · simp [uniform_label];simp_all

#print axioms heapAddr_suffix_digit
#print axioms uniform_label
#print axioms label_gate_cons
#print axioms residueLabelTest_two
#print axioms residueLabelTest_cons
#print axioms residueLabel_exact
end
end PaperI.MFV
