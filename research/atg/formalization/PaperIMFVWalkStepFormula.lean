import PaperIMFVWalkMetadata

/-! One exact bounded metadata transition. The three literal path
levels are read as a pair digit and a single side bit. The selected
residue is checked by a small bounded Euclidean equation. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem sideDigit_eq (v i : Nat) : sideDigit v i=v/2^(3*i)%2 := by
  unfold sideDigit
  rw [Nat.mod_mod_of_dvd _ (by decide:2∣4)]

def walkStepBody (q : Nat) : Formula :=
  let C:=free 0
  let v:=free 1
  let i:=free 2
  let L:=free 3
  let K:=free 4
  (existsN (numeral q) fun b=>NativeFormula.and (lt b (numeral q))
    (NativeFormula.and (digitAt 4 C v (succ (mul (numeral 3) i)) b)
      (existsN one fun s=>NativeFormula.and (digitAt 2 C v (mul (numeral 3) i) s)
        (NativeFormula.and (digitAt 2 C L i s)
          (existsN (numeral q) fun x=>NativeFormula.and (lt x (numeral q))
            (NativeFormula.and (digitAt 4 C K (mul (numeral 2) i) x)
              (existsN (numeral q) fun y=>NativeFormula.and (lt y (numeral q))
                (NativeFormula.and (digitAt 4 C K (mul (numeral 2) (succ i)) y)
                  (NativeFormula.or (NativeFormula.and (eq s zero) (eq x b))
                    (NativeFormula.and (eq s one)
                      (existsN one fun d=>eq (add y (numeral q)) (add b (add x (mul d (numeral q))))))))))))))) 0

def walkStepEnv (C v i L K : Nat) : NEnv listModel :=
  fun n=>if n=0 then C else if n=1 then v else if n=2 then i else if n=3 then L else K

def WalkStep (q v i L K : Nat) : Prop :=
  pairDigit v i<q ∧ L/2^i%2=sideDigit v i ∧
    K/2^(2*i)%4<q ∧ K/2^(2*(i+1))%4<q ∧
    K/2^(2*i)%4=nextResidue q (K/2^(2*(i+1))%4) (pairDigit v i) (sideDigit v i)

theorem walkStepBody_exact (q C v i L K : Nat) (hq:0<q) (s : SEnv listModel)
    (h3:2^(3*i+1)≤C) (h2:2^(2*(i+1))≤C) :
    Eval listModel (walkStepEnv C v i L K) s (walkStepBody q)↔WalkStep q v i L K := by
  simp only [walkStepBody,NativeFormula.and,NativeFormula.or,existsN,lt,eq,free,add,mul,succ,one,zero,numeral,
    Eval,evalTerm,push,listModel,walkStepEnv,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,
    show (3:Nat)≠2 by decide,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,
    show (4:Nat)≠3 by decide]
  constructor
  · rintro ⟨b,hb,⟨hb1,hb2⟩,hbd,z,hz,hzd,hL,x,hx,⟨hx1,hx2⟩,hxd,y,hy,⟨hy1,hy2⟩,hyd,hcase⟩
    have hbD:b=pairDigit v i := ((digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mp hbd).2
    have hzD:z=sideDigit v i := by rw [sideDigit_eq];exact ((digitAt_standard 2 (by decide) _ _ _ _ _ _ _).mp hzd).2
    have hLD:z=L/2^i%2 := ((digitAt_standard 2 (by decide) _ _ _ _ _ _ _).mp hL).2
    have hxD:x=K/2^(2*i)%4 := ((digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mp hxd).2
    have hyD:y=K/2^(2*(i+1))%4 := ((digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mp hyd).2
    change b≤q at hb1
    change x≤q at hx1
    change y≤q at hy1
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    rw [←hbD,←hzD,←hxD,←hyD]
    rcases hcase with ⟨h0,hxB⟩|⟨h1,d,hd,he⟩
    · change z=0 at h0
      simp [nextResidue,h0,hxB]
    · change z=1 at h1
      change y+q=b+(x+d*q) at he
      have he':y+q-b=x+d*q := by omega
      have hmod:(y+q-b)%q=x := by rw [he',Nat.add_comm,Nat.mul_comm d q,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
      simp [nextResidue,h1,hmod]
  · rintro ⟨hb,hL,hx,hy,hstep⟩
    let b:=pairDigit v i
    let z:=sideDigit v i
    let x:=K/2^(2*i)%4
    let y:=K/2^(2*(i+1))%4
    have hz:z<2 := sideDigit_bound _ _
    have h3':2^(3*i)≤C := (Nat.pow_le_pow_right (by decide) (by omega : 3*i≤3*i+1)).trans h3
    have hI:2^i≤C := (Nat.pow_le_pow_right (by decide) (by omega : i≤3*i+1)).trans h3
    have h2':2^(2*i)≤C := (Nat.pow_le_pow_right (by decide) (by omega : 2*i≤2*(i+1))).trans h2
    refine ⟨b,hb.le,⟨hb.le,hb.ne⟩,?_,z,(show z≤1 by omega),?_,?_,x,hx.le,⟨hx.le,hx.ne⟩,?_,y,hy.le,⟨hy.le,hy.ne⟩,?_,?_⟩
    · exact (digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mpr ⟨h3,rfl⟩
    · exact (digitAt_standard 2 (by decide) _ _ _ _ _ _ _).mpr ⟨h3',sideDigit_eq _ _⟩
    · exact (digitAt_standard 2 (by decide) _ _ _ _ _ _ _).mpr ⟨hI,hL.symm⟩
    · exact (digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mpr ⟨h2',rfl⟩
    · exact (digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mpr ⟨h2,rfl⟩
    · change x=nextResidue q y b z at hstep
      by_cases h0:z=0
      · exact Or.inl ⟨h0,by simpa [nextResidue,h0] using hstep⟩
      · have h1:z=1 := by omega
        let d:=(y+q-b)/q
        have hstep':x=(y+q-b)%q := by simpa [nextResidue,h0] using hstep
        have hd0:=Nat.mod_add_div (y+q-b) q
        change (y+q-b)%q+q*d=y+q-b at hd0
        have hB:y+q-b<2*q := by change y<q at hy;omega
        have hd:d≤1 := by
          have hdp:d<2 := (Nat.div_lt_iff_lt_mul hq).mpr (by change y+q-b<2*q;exact hB)
          omega
        have he:y+q=b+(x+d*q) := by rw [Nat.mul_comm q d] at hd0; change b<q at hb; omega
        exact Or.inr ⟨h1,d,hd,he⟩

#print axioms sideDigit_eq
#print axioms walkStepBody_exact
end
end PaperI.MFV
