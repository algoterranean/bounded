import PaperIMFVReverseNumeric

/-! Literal bounded endpoint, branch, and residual phase formulas.
Every arithmetic test accesses the existing supplied prefix rows. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNExponentStd
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem intervalLookupBody_anyEnv (q cap j h l k : Nat) (S : SEnv listModel)
    (hq:0<q) (hk:k<q) (hp:2^h≤cap) :
    Eval listModel (lookupEnv cap j h l k) S (intervalLookupBody q)↔intervalLookup q (S 0) j h l k=true := by
  simp only [intervalLookupBody,minimumEq,NativeFormula.and,NativeFormula.or,existsN,lt,eq,le,bit,free,add,mul,numeral,
    Eval,evalTerm,push,lookupEnv,listModel,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide]
  simp only [intervalLookup,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hP,hpow,u,hu,hU,v,hv,hV,a,_,⟨ha,hane⟩,hA,b,_,⟨hb,hbne⟩,hB,c,hc,_,he⟩
    have hP' : p=2^h := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hpow)
    subst p
    have hu':u=min j l := by
      rcases hU with ⟨h,rfl⟩|⟨h,rfl⟩
      · exact (min_eq_left h).symm
      · exact (min_eq_right h).symm
    have hv':v=min j (l+2^h) := by
      rcases hV with ⟨h,rfl⟩|⟨h,rfl⟩
      · exact (min_eq_left h).symm
      · exact (min_eq_right h).symm
    subst u;subst v
    have ha':a<q := by change a≤q at ha;omega
    have hb':b<q := by change b≤q at hb;omega
    have he':b+q=a+(c*q+k) := he
    have ht:b+q-a=c*q+k := by omega
    have hmod:(b+q-a)%q=k := by rw [ht,Nat.mul_comm c q,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
    exact ⟨a,ha',b,hb',⟨hA,hB⟩,hmod⟩
  · rintro ⟨a,ha,b,hb,⟨hA,hB⟩,hmod⟩
    let c:=(b+q-a)/q
    have hc:c≤2 := by
      have hd:=Nat.mod_add_div (b+q-a) q
      change (b+q-a)%q+q*c=b+q-a at hd
      have hh:q*c<2*q := by omega
      have hc':q*c/q<2 := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hh)
      rw [Nat.mul_div_cancel_left _ hq] at hc'
      omega
    have he:b+q=a+(c*q+k) := by
      have hD:=Nat.mod_add_div (b+q-a) q
      change (b+q-a)%q+q*c=b+q-a at hD
      rw [hmod,Nat.mul_comm q c] at hD;omega
    have hu : ((j≤l∧min j l=j)∨(l≤j∧min j l=l)) := by
      by_cases h:j≤l
      · exact Or.inl ⟨h,min_eq_left h⟩
      · exact Or.inr ⟨by omega,min_eq_right (by omega)⟩
    have hv : ((j≤l+2^h∧min j (l+2^h)=j)∨(l+2^h≤j∧min j (l+2^h)=l+2^h)) := by
      by_cases h:j≤l+2^h
      · exact Or.inl ⟨h,min_eq_left h⟩
      · exact Or.inr ⟨by omega,min_eq_right (by omega)⟩
    refine ⟨2^h,hp,?_,min j l,Nat.min_le_left _ _,hu,min j (l+2^h),Nat.min_le_left _ _,hv,a,ha.le,⟨ha.le,ha.ne⟩,hA,
      b,hb.le,⟨hb.le,hb.ne⟩,hB,c,hc,⟨hk.le,hk.ne⟩,he⟩
    exact (graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ _).mpr rfl)


def intervalAt (q : Nat) (C j h l k : E) : P := fun d=>
  subBound (fun i=>if i=0 then C d else if i=1 then j d else if i=2 then h d else if i=3 then l d else k d) id (intervalLookupBody q)

theorem intervalAt_exact (q : Nat) (hq:0<q) (C j h l k : E) (d : Nat)
    (n : NEnv listModel) (s : SEnv listModel)
    (hk:(show Nat from evalTerm listModel n s (k d))<q)
    (hp:2^(show Nat from evalTerm listModel n s (h d))≤(show Nat from evalTerm listModel n s (C d))) :
    Eval listModel n s (intervalAt q C j h l k d)↔
      intervalLookup q (s 0) (evalTerm listModel n s (j d)) (evalTerm listModel n s (h d)) (evalTerm listModel n s (l d)) (evalTerm listModel n s (k d))=true := by
  unfold intervalAt
  rw [eval_subBound]
  have hn:subNEnv listModel n s (fun i=>if i=0 then C d else if i=1 then j d else if i=2 then h d else if i=3 then l d else k d)=
    lookupEnv (evalTerm listModel n s (C d)) (evalTerm listModel n s (j d)) (evalTerm listModel n s (h d)) (evalTerm listModel n s (l d)) (evalTerm listModel n s (k d)) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> by_cases h3:i=3 <;> simp [lookupEnv,subNEnv,h0,h1,h2,h3]
  rw [hn]
  exact intervalLookupBody_anyEnv q _ _ _ _ _ s hq hk hp

def branchBody (q : Nat) : Formula :=
  let C:=free 0
  let j:=free 1
  let h:=free 2
  let l:=free 3
  let k:=free 4
  let b:=free 5
  (NativeFormula.and (lt b (numeral q))
    (NativeFormula.and (intervalAt q C j h l b)
      (existsN C fun P=>NativeFormula.and (GraphAt cnExp h P)
        (existsN (numeral q) fun u=>NativeFormula.and (lt u (numeral q))
          (NativeFormula.and (existsN one fun d=>eq (add k (numeral q)) (add b (add u (mul d (numeral q)))))
            (intervalAt q C j h (add l P) u)))))) 0

def branchEnv (C j h l k b : Nat) : NEnv listModel :=
  fun i=>if i=0 then C else if i=1 then j else if i=2 then h else if i=3 then l else if i=4 then k else b

theorem branchBody_exact (q C j h l k b : Nat) (hq:0<q) (hk:k<q) (hp:2^h≤C)
    (s : SEnv listModel) :
    Eval listModel (branchEnv C j h l k b) s (branchBody q)↔branchLookup q (s 0) j h l k b=true := by
  simp only [branchBody,NativeFormula.and,existsN,lt,eq,free,add,mul,numeral,one,Eval,evalTerm,push,listModel,
    branchEnv,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,
    show (3:Nat)≠2 by decide,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,
    show (4:Nat)≠3 by decide,show (5:Nat)≠0 by decide,show (5:Nat)≠1 by decide,show (5:Nat)≠2 by decide,
    show (5:Nat)≠3 by decide,show (5:Nat)≠4 by decide]
  unfold branchLookup
  constructor
  · rintro ⟨⟨hb,hbn⟩,hL,P,hp',hg,u,hu,⟨hu1,hu2⟩,⟨d,hd,he⟩,hR⟩
    change b≤q at hb
    change b≠q at hbn
    have hb':b<q := by omega
    change u≤q at hu1
    change u≠q at hu2
    have hu':u<q := by omega
    have hP:P=2^h := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hg)
    change k+q=b+(u+d*q) at he
    have he':k+q-b=u+d*q := by omega
    have hm:(k+q-b)%q=u := by rw [he',Nat.add_comm,Nat.mul_comm d q,Nat.mul_add_mod,Nat.mod_eq_of_lt hu']
    rw [if_pos hb',Bool.and_eq_true,hm]
    refine ⟨?_,?_⟩
    · refine (intervalAt_exact q hq _ _ _ _ _ _ _ _ ?_ ?_).mp hL
      · exact hb'
      · exact hp
    · have HH:intervalLookup q (s 0) j h (l+P) u=true := by
        refine (intervalAt_exact q hq _ _ _ _ _ _ _ _ ?_ ?_).mp hR
        · exact hu'
        · exact hp
      rwa [hP] at HH
  · by_cases hb:b<q
    · rw [if_pos hb,Bool.and_eq_true]
      rintro ⟨hL,hR⟩
      let P:=2^h
      let u:=(k+q-b)%q
      let d:=(k+q-b)/q
      have hu:u<q := Nat.mod_lt _ hq
      have hd:d≤1 := by
        have hh:d<2 := (Nat.div_lt_iff_lt_mul hq).mpr (by change k+q-b<2*q;omega)
        omega
      have he:k+q=b+(u+d*q) := by
        have hh:=Nat.mod_add_div (k+q-b) q
        change u+q*d=k+q-b at hh
        rw [Nat.mul_comm q d] at hh;omega
      refine ⟨⟨hb.le,hb.ne⟩,?_,P,hp,?_,u,hu.le,⟨hu.le,hu.ne⟩,⟨d,hd,he⟩,?_⟩
      · refine (intervalAt_exact q hq _ _ _ _ _ _ _ _ ?_ ?_).mpr hL <;> assumption
      · exact (graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ _).mpr rfl)
      · refine (intervalAt_exact q hq _ _ _ _ _ _ _ _ ?_ ?_).mpr hR <;> assumption
    · simp [hb]

def branchAt (q : Nat) (C j h l k b : E) : P := fun d=>
  subBound (fun i=>if i=0 then C d else if i=1 then j d else if i=2 then h d else if i=3 then l d else if i=4 then k d else b d) id (branchBody q)

theorem branchAt_exact (q : Nat) (hq:0<q) (C j h l k b : E) (d : Nat)
    (n : NEnv listModel) (s : SEnv listModel)
    (hk:(show Nat from evalTerm listModel n s (k d))<q)
    (hp:2^(show Nat from evalTerm listModel n s (h d))≤(show Nat from evalTerm listModel n s (C d))) :
    Eval listModel n s (branchAt q C j h l k b d)↔
      branchLookup q (s 0) (evalTerm listModel n s (j d)) (evalTerm listModel n s (h d)) (evalTerm listModel n s (l d)) (evalTerm listModel n s (k d)) (evalTerm listModel n s (b d))=true := by
  unfold branchAt
  rw [eval_subBound]
  have hn:subNEnv listModel n s (fun i=>if i=0 then C d else if i=1 then j d else if i=2 then h d else if i=3 then l d else if i=4 then k d else b d)=
    branchEnv (evalTerm listModel n s (C d)) (evalTerm listModel n s (j d)) (evalTerm listModel n s (h d)) (evalTerm listModel n s (l d)) (evalTerm listModel n s (k d)) (evalTerm listModel n s (b d)) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> by_cases h3:i=3 <;> by_cases h4:i=4 <;> simp [branchEnv,subNEnv,h0,h1,h2,h3,h4]
  rw [hn]
  exact branchBody_exact q _ _ _ _ _ _ hq hk hp s

def phaseBody (q : Nat) : Formula :=
  let C:=free 0
  let j:=free 1
  let m:=free 2
  let l:=free 3
  let k:=free 4
  let r:=free 5
  let b:=free 6
  (NativeFormula.or (NativeFormula.and (eq r zero) (intervalAt q C j m l k))
    (existsN m fun h=>NativeFormula.and (eq m (succ h))
      (NativeFormula.or
        (NativeFormula.and (eq r one) (NativeFormula.or (branchAt q C j h l k (mul (numeral 2) b)) (branchAt q C j h l k (succ (mul (numeral 2) b)))))
        (NativeFormula.and (eq r (numeral 2)) (branchAt q C j h l k b))))) 0

def phaseEnv (C j m l k r b : Nat) : NEnv listModel :=
  fun i=>if i=0 then C else if i=1 then j else if i=2 then m else if i=3 then l else if i=4 then k else if i=5 then r else b

theorem phaseBody_exact (q C j m l k r b : Nat) (hq:0<q) (hk:k<q) (hp:2^m≤C)
    (s : SEnv listModel) :
    Eval listModel (phaseEnv C j m l k r b) s (phaseBody q)↔phaseRead q (s 0) j m l k r b=true := by
  simp only [phaseBody,NativeFormula.and,NativeFormula.or,existsN,eq,free,add,mul,numeral,succ,one,zero,Eval,evalTerm,push,listModel,
    phaseEnv,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    show (5:Nat)≠0 by decide,show (5:Nat)≠1 by decide,show (5:Nat)≠2 by decide,show (5:Nat)≠3 by decide,show (5:Nat)≠4 by decide,
    show (6:Nat)≠0 by decide,show (6:Nat)≠1 by decide,show (6:Nat)≠2 by decide,show (6:Nat)≠3 by decide,show (6:Nat)≠4 by decide,show (6:Nat)≠5 by decide]
  unfold phaseRead
  constructor
  · rintro (⟨hr,hL⟩|⟨h,hh,hm,H⟩)
    · change r=0 at hr
      rw [if_pos hr]
      refine (intervalAt_exact q hq _ _ _ _ _ _ _ _ ?_ ?_).mp hL <;> assumption
    · change m=h+1 at hm
      have h0:m≠0 := by omega
      have he:m-1=h := by omega
      have hP:2^h≤C := (Nat.pow_le_pow_right (by decide) (by omega)).trans hp
      rcases H with ⟨h1,hL|hR⟩|⟨h2,hB⟩
      · have hr:r=1:=h1
        rw [if_neg (by omega),if_neg h0,if_pos hr,he,Bool.or_eq_true]
        apply Or.inl
        refine (branchAt_exact q hq _ _ _ _ _ _ _ _ _ ?_ ?_).mp hL <;> assumption
      · have hr:r=1:=h1
        rw [if_neg (by omega),if_neg h0,if_pos hr,he,Bool.or_eq_true]
        apply Or.inr
        refine (branchAt_exact q hq _ _ _ _ _ _ _ _ _ ?_ ?_).mp hR <;> assumption
      · have hr:r=2:=h2
        rw [if_neg (by omega),if_neg h0,if_neg (by omega),if_pos hr,he]
        refine (branchAt_exact q hq _ _ _ _ _ _ _ _ _ ?_ ?_).mp hB <;> assumption
  · by_cases hr:r=0
    · rw [if_pos hr]
      intro H
      refine Or.inl ⟨hr,?_⟩
      refine (intervalAt_exact q hq _ _ _ _ _ _ _ _ ?_ ?_).mpr H <;> assumption
    · rw [if_neg hr]
      by_cases hm:m=0
      · simp [hm]
      · rw [if_neg hm]
        let h:=m-1
        have hB:2^h≤C := (Nat.pow_le_pow_right (by decide) (by unfold h;omega)).trans hp
        have he:m=h+1 := by unfold h;omega
        by_cases h1:r=1
        · rw [if_pos h1,Bool.or_eq_true]
          rintro (HL|HR)
          · refine Or.inr ⟨h,(show h≤m from Nat.sub_le _ _),he,Or.inl ⟨h1,Or.inl ?_⟩⟩
            refine (branchAt_exact q hq _ _ _ _ _ _ _ _ _ ?_ ?_).mpr HL <;> assumption
          · refine Or.inr ⟨h,(show h≤m from Nat.sub_le _ _),he,Or.inl ⟨h1,Or.inr ?_⟩⟩
            refine (branchAt_exact q hq _ _ _ _ _ _ _ _ _ ?_ ?_).mpr HR <;> assumption
        · rw [if_neg h1]
          by_cases h2:r=2
          · rw [if_pos h2]
            intro H
            refine Or.inr ⟨h,(show h≤m from Nat.sub_le _ _),he,Or.inr ⟨h2,?_⟩⟩
            refine (branchAt_exact q hq _ _ _ _ _ _ _ _ _ ?_ ?_).mpr H <;> assumption
          · simp [h2]

#print axioms intervalLookupBody_anyEnv
#print axioms intervalAt_exact
#print axioms branchBody_exact
#print axioms branchAt_exact
#print axioms phaseBody_exact
end
end PaperI.MFV
