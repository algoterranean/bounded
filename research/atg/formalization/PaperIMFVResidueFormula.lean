import PaperIMFVPhaseFormula

/-! Entire literal residue-node reverse value formula. All metadata
are bounded numbers, including the completed blocks of the actual
node's binary address. Only supplied modular row bits are accessed. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNExponentStd
noncomputable section
open scoped Classical
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def phaseAt (q : Nat) (C j m l k r b : E) : P := fun d=>
  subBound (fun i=>if i=0 then C d else if i=1 then j d else if i=2 then m d else if i=3 then l d else if i=4 then k d else if i=5 then r d else b d) id (phaseBody q)

theorem phaseAt_exact (q : Nat) (hq:0<q) (C j m l k r b : E) (d : Nat)
    (n : NEnv listModel) (s : SEnv listModel)
    (hk:(show Nat from evalTerm listModel n s (k d))<q)
    (hp:2^(show Nat from evalTerm listModel n s (m d))≤(show Nat from evalTerm listModel n s (C d))) :
    Eval listModel n s (phaseAt q C j m l k r b d)↔
      phaseRead q (s 0) (evalTerm listModel n s (j d)) (evalTerm listModel n s (m d)) (evalTerm listModel n s (l d))
        (evalTerm listModel n s (k d)) (evalTerm listModel n s (r d)) (evalTerm listModel n s (b d))=true := by
  unfold phaseAt
  rw [eval_subBound]
  have hn:subNEnv listModel n s (fun i=>if i=0 then C d else if i=1 then j d else if i=2 then m d else if i=3 then l d else if i=4 then k d else if i=5 then r d else b d)=
    phaseEnv (evalTerm listModel n s (C d)) (evalTerm listModel n s (j d)) (evalTerm listModel n s (m d)) (evalTerm listModel n s (l d))
      (evalTerm listModel n s (k d)) (evalTerm listModel n s (r d)) (evalTerm listModel n s (b d)) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> by_cases h3:i=3 <;> by_cases h4:i=4 <;> by_cases h5:i=5 <;>
      simp [phaseEnv,subNEnv,h0,h1,h2,h3,h4,h5]
  rw [hn]
  exact phaseBody_exact q _ _ _ _ _ _ _ hq hk hp s

def residueNodeBody (q : Nat) : Formula :=
  let C:=free 0
  let v:=free 1
  let D:=free 2
  let j:=free 3
  let h:=free 4
  let k:=free 5
  (existsN h fun d=>existsN (numeral 2) fun r=>NativeFormula.and (eq D (add (mul (numeral 3) d) r))
    (existsN C fun P=>NativeFormula.and (GraphAt cnExp r P)
      (existsN v fun w=>existsN P fun b=>NativeFormula.and (lt b P)
        (NativeFormula.and (eq v (add (mul w P) b))
          (existsN h fun m=>NativeFormula.and (eq h (add d m))
            (existsN C fun N=>NativeFormula.and (GraphAt cnExp d N)
              (existsN C fun E=>NativeFormula.and (GraphAt cnExp m E)
                (existsN N fun L=>existsN (mul (numeral 4) (mul N N)) fun K=>
                  NativeFormula.and (walkAt q C w d N k L K)
                    (existsN (numeral q) fun k'=>NativeFormula.and (lt k' (numeral q))
                      (NativeFormula.and (digitAt 4 C K zero k')
                        (phaseAt q C j m (mul L E) k' r b))))))))))) 0

def residueNodeEnv (C v D j h k : Nat) : NEnv listModel :=
  fun i=>if i=0 then C else if i=1 then v else if i=2 then D else if i=3 then j else if i=4 then h else k

theorem residueNodeBody_exact (q C v D j h k : Nat) (hq:q=2∨q=3)
    (hk:k<q) (hD:D≤3*h) (hC:2^(3*h)≤C) (hC':4≤C) (s : SEnv listModel) :
    Eval listModel (residueNodeEnv C v D j h k) s (residueNodeBody q)↔
      residueNumericRead q (s 0) j h k v D=true := by
  have hq0:0<q := by omega
  simp only [residueNodeBody,NativeFormula.and,existsN,lt,eq,free,add,mul,numeral,zero,Eval,evalTerm,push,listModel,
    residueNodeEnv,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    show (5:Nat)≠0 by decide,show (5:Nat)≠1 by decide,show (5:Nat)≠2 by decide,show (5:Nat)≠3 by decide,show (5:Nat)≠4 by decide]
  unfold residueNumericRead
  constructor
  · rintro ⟨d,hd,r,hr,hDr,P,hP,hPg,w,hw,b,hb,⟨hb1,hb2⟩,hv,m,hm,hh,N,hN,hNg,E,hE,hEg,L,hL,K,hK,hwalk,k',hk',⟨hk1,hk2⟩,hfinal,hphase⟩
    change d≤h at hd
    change r≤2 at hr
    change D=3*d+r at hDr
    have hPr:P=2^r := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hPg)
    have hNd:N=2^d := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hNg)
    have hEm:E=2^m := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hEg)
    change h=d+m at hh
    change v=w*P+b at hv
    change b≤P at hb1
    change b≠P at hb2
    have hb':b<P := by omega
    have hP0:0<P := by rw [hPr];exact Nat.two_pow_pos _
    have hdiv:v/P=w := by rw [hv,Nat.mul_comm w P,Nat.mul_add_div hP0,Nat.div_eq_of_lt hb',Nat.add_zero]
    have hmod:v%P=b := by rw [hv,Nat.mul_comm w P,Nat.mul_add_mod,Nat.mod_eq_of_lt hb']
    have hdd:D/3=d := by rw [hDr,Nat.mul_add_div (by decide:0<3),Nat.div_eq_of_lt (by omega:r<3),Nat.add_zero]
    have hrr:D%3=r := by rw [hDr,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega:r<3)]
    have hmd:WalkMetadata q w d k L K := by
      refine (walkAt_exact q hq0 _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_).mp hwalk
      · exact hNd
      · exact hk
      · exact (Nat.pow_le_pow_right (by decide) (by omega:3*d≤3*h)).trans hC
    have hF:=WalkMetadata_final _ _ _ _ _ _ hmd
    have hk'':k'<q := by change k'≤q at hk1;omega
    have hkF:k'=K%4 := by
      have hf:=((digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mp hfinal).2
      change k'=K/2^0%4 at hf;simpa using hf
    rw [hdd,hrr]
    dsimp only
    rw [←hPr,hdiv,if_pos hF.1,hmod,←hF.2.1,←hF.2.2,←hkF,show h-d=m by omega,←hEm]
    refine (phaseAt_exact q hq0 _ _ _ _ _ _ _ _ _ _ ?_ ?_).mp hphase
    · exact hk''
    · exact (Nat.pow_le_pow_right (by decide) (by omega:m≤3*h)).trans hC
  · by_cases H:legalWalk q (v/2^(D%3)) (D/3)
    · rw [if_pos H]
      intro HH
      let d:=D/3
      let r:=D%3
      let P:=2^r
      let w:=v/P
      let b:=v%P
      let m:=h-d
      let N:=2^d
      let E:=2^m
      let L:=walkIndex w d
      let K:=walkCode q w d k
      let k':=K%4
      have hd:d≤h := by unfold d;omega
      have hr:r≤2 := by unfold r;omega
      have hDr:D=3*d+r := by have ht:=Nat.mod_add_div D 3;change r+3*d=D at ht;omega
      have hP0:0<P := Nat.two_pow_pos _
      have hP:P≤C := (Nat.pow_le_pow_right (by decide) hr).trans hC'
      have hN:N≤C := (Nat.pow_le_pow_right (by decide) (by omega:d≤3*h)).trans hC
      have hE:E≤C := (Nat.pow_le_pow_right (by decide) (by unfold m;omega : m≤3*h)).trans hC
      have hb:b<P := Nat.mod_lt _ hP0
      have hv:v=w*P+b := by have hh:=Nat.mod_add_div v P;change b+P*w=v at hh;rw [Nat.mul_comm P w] at hh;omega
      have hm:WalkMetadata q w d k L K := WalkMetadata_exists _ _ _ _ hq hk H
      have hF:=WalkMetadata_final _ _ _ _ _ _ hm
      have hk':k'<q := by unfold k';rw [hF.2.2];exact walkResidue_bound _ _ _ _ hq0 hk H
      refine ⟨d,hd,r,hr,hDr,P,hP,?_,w,Nat.div_le_self _ _,b,hb.le,⟨hb.le,hb.ne⟩,hv,m,(show m≤h from Nat.sub_le _ _),(show h=d+m by unfold m;omega),N,hN,?_,E,hE,?_,L,hm.1.le,K,?_,?_,k',hk'.le,⟨hk'.le,hk'.ne⟩,?_,?_⟩
      · exact (graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ _).mpr rfl)
      · exact (graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ _).mpr rfl)
      · exact (graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ _).mpr rfl)
      · change K≤4*(N*N);simpa [N,pow_two] using hm.2.1.le
      · refine (walkAt_exact q hq0 _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_).mpr hm
        · rfl
        · exact hk
        · exact (Nat.pow_le_pow_right (by decide) (by omega:3*d≤3*h)).trans hC
      · apply (digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mpr
        change 2^0≤C∧k'=K/2^0%4
        simp [k'];omega
      · refine (phaseAt_exact q hq0 _ _ _ _ _ _ _ _ _ _ ?_ ?_).mpr ?_
        · exact hk'
        · exact hE
        · change phaseRead q (s 0) j m (L*E) k' r b=true
          rw [show k'=walkResidue q w d k from hF.2.2]
          exact HH
    · simp [H]

#print axioms phaseAt_exact
#print axioms residueNodeBody_exact
end
end PaperI.MFV
