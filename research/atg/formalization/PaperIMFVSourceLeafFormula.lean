import PaperIMFVWalkFormula
import PaperIMFVLeafWalk

/-! Literal bounded acquisition of a physical source leaf. A first
quotient chooses the host slot; a bounded path record supplies one
literal input address and final residue. Constant host padding is
handled directly. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
open ATGPaperIIITrace
noncomputable section
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def sourceLeafBody (q : Nat) : Formula :=
  let x:=free 0
  let a:=free 1
  let t:=free 2
  let h:=free 3
  let P:=free 4
  let N:=free 5
  let v:=add a x
  let B:=mul N (mul N N)
  let cap:=mul (numeral 4) (mul a a)
  (NativeFormula.and (lt x a)
    (existsN v fun z=>existsN B fun r=>NativeFormula.and (lt r B)
      (NativeFormula.and (eq v (add (mul z B) r))
        (existsN z fun s=>NativeFormula.and (eq z (add P s))
          (NativeFormula.or (eq s (mul (succ t) (numeral q)))
            (NativeFormula.and (lt s (mul (succ t) (numeral q)))
              (existsN t fun j=>existsN (numeral q) fun k=>NativeFormula.and (lt k (numeral q))
                (NativeFormula.and (eq s (add (mul j (numeral q)) k))
                  (existsN N fun L=>existsN (mul (numeral 4) (mul N N)) fun K=>
                    NativeFormula.and (walkAt q cap v h N k L K)
                      (existsN one fun f=>NativeFormula.and (digitAt 4 cap K zero f)
                        (NativeFormula.or
                          (NativeFormula.and (eq f one) (NativeFormula.and (lt L j) (bit L 0)))
                          (NativeFormula.and (eq f zero) (NativeFormula.not (NativeFormula.and (lt L j) (bit L 0))))))))))))))) 0

def sourceLeafEnv (x a t h P N : Nat) : NEnv listModel :=
  fun n=>if n=0 then x else if n=1 then a else if n=2 then t else if n=3 then h else if n=4 then P else if n=5 then N else (0:Nat)

theorem sourceLeafBody_exact (q x t h g : Nat) (hq:q=2∨q=3) (S : SEnv listModel) :
    Eval listModel (sourceLeafEnv x (2^(3*h+g)) t h (2^g) (2^h)) S (sourceLeafBody q)↔
      x<2^(3*h+g)∧sourceLeafTest q (S 0) t h g (2^(3*h+g)+x) := by
  let X:=S 0
  let a:=2^(3*h+g)
  let P:=2^g
  let N:=2^h
  let B:=2^(3*h)
  let v:=a+x
  let C:=4*a*a
  have hB:B=N*(N*N) := by unfold B N;rw [show 3*h=h+h+h by omega,pow_add,pow_add];ring
  have hA:a=B*P := by unfold a B P;rw [pow_add]
  have hB0:0<B := Nat.two_pow_pos _
  have hP0:0<P := Nat.two_pow_pos _
  have ha0:0<a := Nat.two_pow_pos _
  have hBa:B≤a := by rw [hA]; exact Nat.le_mul_of_pos_right _ hP0
  have haC:a≤C := by unfold C; nlinarith
  have hC:B≤C := hBa.trans haC
  have hq0:0<q := by omega
  have hq1:1<q := by omega
  change Eval listModel (sourceLeafEnv x a t h P N) S (sourceLeafBody q)↔x<a∧sourceLeafTest q X t h g v
  simp only [sourceLeafBody,NativeFormula.and,NativeFormula.or,NativeFormula.not,existsN,lt,eq,free,add,mul,succ,one,zero,numeral,bit,
    Eval,evalTerm,push,listModel,sourceLeafEnv,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    show (5:Nat)≠0 by decide,show (5:Nat)≠1 by decide,show (5:Nat)≠2 by decide,show (5:Nat)≠3 by decide,show (5:Nat)≠4 by decide]
  constructor
  · rintro ⟨⟨hx,hxn⟩,z,hz,r,hr,⟨hr1,hr2⟩,he,s,hs,hsum,H⟩
    change x≤a at hx
    change x≠a at hxn
    change r≤N*(N*N) at hr1
    change r≠N*(N*N) at hr2
    rw [←hB] at hr1 hr2
    change v=z*(N*(N*N))+r at he
    rw [←hB] at he
    have hr':r<B := by omega
    have hz':v/B=z := by rw [he,Nat.mul_comm z B,Nat.mul_add_div hB0,Nat.div_eq_of_lt hr',Nat.add_zero]
    change z=P+s at hsum
    have hS:v/B-P=s := by omega
    refine ⟨by omega,?_⟩
    unfold sourceLeafTest
    change (v/B-P=(t+1)*q∨v/B-P<(t+1)*q∧_)
    rw [hS]
    rcases H with H|⟨⟨hs1,hs2⟩,j,hj,k,hk,⟨hk1,hk2⟩,hjk,L,hL,K,hK,hw,f,hf,hfd,hcase⟩
    · exact Or.inl H
    · change s≤(t+1)*q at hs1
      change s≠(t+1)*q at hs2
      change k≤q at hk1
      change k≠q at hk2
      have hk':k<q := by omega
      change s=j*q+k at hjk
      have hd:s/q=j := by rw [hjk,Nat.mul_comm j q,Nat.mul_add_div hq0,Nat.div_eq_of_lt hk',Nat.add_zero]
      have hm:s%q=k := by rw [hjk,Nat.mul_comm j q,Nat.mul_add_mod,Nat.mod_eq_of_lt hk']
      have hw':WalkMetadata q v h k L K := by
        refine (walkAt_exact q hq0 _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_).mp hw
        · rfl
        · exact hk'
        · change B≤4*(a*a);simpa [C,Nat.mul_assoc] using hC
      have hp:=WalkMetadata_final _ _ _ _ _ _ hw'
      have hF:f=K%4 := by
        have hh:=((digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mp hfd).2
        change f=K/2^0%4 at hh
        simpa using hh
      refine Or.inr ⟨by omega,?_⟩
      rw [hd,hm]
      refine ⟨hp.1,?_⟩
      rw [←hp.2.1,←hp.2.2,←hF,Nat.zero_add]
      rcases hcase with ⟨hf1,⟨⟨hLj,hLjn⟩,hbit⟩⟩|⟨hf0,hn⟩
      · change L≤j at hLj
        have hLj':L<j := by omega
        have H:L<j∧X.getD L false=true := ⟨hLj',hbit⟩
        rw [prefixBit,if_pos H,hf1,Nat.mod_eq_of_lt hq1]
      · have hn':¬(L<j∧X.getD L false=true) := by
          intro H
          exact hn ⟨⟨H.1.le,H.1.ne⟩,H.2⟩
        rw [prefixBit,if_neg hn',hf0,Nat.zero_mod]
  · rintro ⟨hx,H⟩
    let z:=v/B
    let r:=v%B
    let s:=z-P
    have hr:r<B := Nat.mod_lt _ hB0
    have hdiv:v=z*B+r := by
      have hh:=Nat.mod_add_div v B
      change r+B*z=v at hh
      rw [Nat.mul_comm B z] at hh;omega
    have hZ:P≤z := by
      apply (Nat.le_div_iff_mul_le hB0).mpr
      change P*B≤v
      rw [Nat.mul_comm P B,←hA];unfold v;omega
    have hs:s≤z := Nat.sub_le _ _
    have hsum:z=P+s := by unfold s;omega
    refine ⟨⟨hx.le,hx.ne⟩,z,Nat.div_le_self _ _,r,?_,?_,?_,s,hs,hsum,?_⟩
    · change r≤N*(N*N);rw [←hB];exact hr.le
    · change r≤N*(N*N)∧r≠N*(N*N);rw [←hB];exact ⟨hr.le,hr.ne⟩
    · change v=z*(N*(N*N))+r;rw [←hB];exact hdiv
    change (s=(t+1)*q∨s<(t+1)*q∧residueLeafTest q X (s/q) h 0 (s%q) v) at H
    rcases H with he|⟨hS,hW,hV⟩
    · exact Or.inl he
    · let j:=s/q
      let k:=s%q
      let L:=walkIndex v h
      let K:=walkCode q v h k
      have hj:j≤t := by have hh: j<t+1 := (Nat.div_lt_iff_lt_mul hq0).mpr hS;omega
      have hk:k<q := Nat.mod_lt _ hq0
      have hjk:s=j*q+k := by
        have hh:=Nat.mod_add_div s q
        change k+q*j=s at hh;rw [Nat.mul_comm] at hh;omega
      have hM:=WalkMetadata_exists q v h k hq hk hW
      have hF:=WalkMetadata_final _ _ _ _ _ _ hM
      have hV':prefixBit X j L%q=K%4 := by
        change prefixBit X j (0+walkIndex v h)%q=walkResidue q v h k at hV
        rw [Nat.zero_add] at hV
        exact hV.trans hF.2.2.symm
      let f:=K%4
      have hf:f=0∨f=1 := by
        unfold f
        rw [←hV']
        unfold prefixBit
        split <;> simp [Nat.mod_eq_of_lt hq1]
      have hf1:f≤1 := by rcases hf with h|h <;> omega
      refine Or.inr ⟨⟨hS.le,hS.ne⟩,j,hj,k,hk.le,⟨hk.le,hk.ne⟩,hjk,L,hM.1.le,K,?_,?_,f,hf1,?_,?_⟩
      · change K≤4*(N*N)
        simpa [N,pow_two] using hM.2.1.le
      · refine (walkAt_exact q hq0 _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_).mpr hM
        · rfl
        · exact hk
        · change B≤4*(a*a);simpa [C,Nat.mul_assoc] using hC
      · apply (digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mpr
        change 2^0≤4*(a*a)∧f=K/2^0%4
        simp [f];nlinarith
      · by_cases hS':L<j∧X.getD L false=true
        · have h1:f=1 := by change K%4=1;rw [←hV',prefixBit,if_pos hS',Nat.mod_eq_of_lt hq1]
          exact Or.inl ⟨h1,⟨⟨hS'.1.le,hS'.1.ne⟩,hS'.2⟩⟩
        · have h0:f=0 := by change K%4=0;rw [←hV',prefixBit,if_neg hS',Nat.zero_mod]
          exact Or.inr ⟨h0,fun hh=>hS' ⟨by have h1:L≤j:=hh.1.1;have h2:L≠j:=hh.1.2;omega,hh.2⟩⟩

#print axioms sourceLeafBody_exact
end
end PaperI.MFV
