import PaperIMFVSlotFormula

/-! Literal globally addressed reverse evaluation array: zero address
and host OR nodes, actual host slot quotient, or literal residue path
certificate. All size caps are polynomial in the physical heap size. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNExponentStd
noncomputable section
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

def reverseBody (q : Nat) : Formula :=
  let v:=free 0
  let a:=free 1
  let t:=free 2
  let h:=free 3
  let g:=free 4
  let P:=free 5
  let C:=mul (numeral 4) (mul a a)
  (NativeFormula.and (lt v (mul (numeral 2) a))
    (NativeFormula.or (eq v zero)
      (existsN (add (mul (numeral 3) h) g) fun d=>
        existsN C fun A=>NativeFormula.and (GraphAt cnExp d A)
          (NativeFormula.and (le A v)
            (NativeFormula.and (lt v (mul (numeral 2) A))
              (NativeFormula.or
                (NativeFormula.and (lt d g)
                  (existsN g fun e=>NativeFormula.and (eq g (add d e))
                    (existsN C fun B=>NativeFormula.and (GraphAt cnExp e B)
                      (existsN v fun l=>NativeFormula.and (eq v (add A l))
                        (existsN B fun r=>NativeFormula.and (lt r B) (slotAt q C t h (add (mul l B) r)))))))
                (existsN (mul (numeral 3) h) fun D=>NativeFormula.and (eq d (add g D))
                  (existsN C fun B=>NativeFormula.and (GraphAt cnExp D B)
                    (existsN v fun s=>existsN B fun r=>NativeFormula.and (lt r B)
                      (NativeFormula.and (eq v (add (mul (add P s) B) r))
                        (NativeFormula.or (eq s (mul (succ t) (numeral q)))
                          (NativeFormula.and (lt s (mul (succ t) (numeral q)))
                            (existsN t fun j=>existsN (numeral q) fun k=>NativeFormula.and (lt k (numeral q))
                              (NativeFormula.and (eq s (add (mul j (numeral q)) k)) (residueNodeAt q C v D j h k))))))))))))))) 0

def reverseEnv (v a t h g P : Nat) : NEnv listModel :=
  fun i=>if i=0 then v else if i=1 then a else if i=2 then t else if i=3 then h else if i=4 then g else if i=5 then P else (0:Nat)

theorem reverseBody_exact (q v t h g : Nat) (hq:q=2∨q=3) (S : SEnv listModel) :
    Eval listModel (reverseEnv v (2^(3*h+g)) t h g (2^g)) S (reverseBody q)↔
      v<2*2^(3*h+g)∧reverseValue q (S 0) t h g v=true := by
  let a:=2^(3*h+g)
  let P:=2^g
  let C:=4*(a*a)
  have ha0:0<a := Nat.two_pow_pos _
  have hCa:a≤C := by unfold C;nlinarith
  have hC0:4≤C := by unfold C;nlinarith
  have hCh:2^(3*h)≤C := (Nat.pow_le_pow_right (by decide) (by omega:3*h≤3*h+g)).trans hCa
  have hCh':2^h≤C := (Nat.pow_le_pow_right (by decide) (by omega:h≤3*h)).trans hCh
  have hCg:2^g≤C := (Nat.pow_le_pow_right (by decide) (by omega:g≤3*h+g)).trans hCa
  have hq0:0<q := by omega
  change Eval listModel (reverseEnv v a t h g P) S (reverseBody q)↔v<2*a∧_
  simp only [reverseBody,NativeFormula.and,NativeFormula.or,existsN,lt,eq,le,free,add,mul,succ,one,zero,numeral,Eval,evalTerm,push,listModel,
    reverseEnv,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    show (5:Nat)≠0 by decide,show (5:Nat)≠1 by decide,show (5:Nat)≠2 by decide,show (5:Nat)≠3 by decide,show (5:Nat)≠4 by decide]
  constructor
  · rintro ⟨⟨hv,hvn⟩,H⟩
    change v≤2*a at hv
    change v≠2*a at hvn
    refine ⟨by omega,?_⟩
    rcases H with h0|⟨d,hd,A,hA,hAg,hAv,⟨hva,hvan⟩,H⟩
    · change v=0 at h0
      simp [reverseValue,h0]
    · have hAp:A=2^d := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hAg)
      change A≤v at hAv
      change v≤2*A at hva
      change v≠2*A at hvan
      have h0:v≠0 := by
        have hA0:0<A := by rw [hAp];exact Nat.two_pow_pos _
        omega
      have hdlog:v.log2=d := (Nat.log2_eq_iff h0).mpr (by rw [←hAp,pow_succ,←hAp];omega)
      unfold reverseValue
      rw [if_neg h0,hdlog]
      rcases H with ⟨⟨hdg,hdgn⟩,e,he,hge,B,hB,hBg,l,hl,hv',r,hr,⟨hr1,hr2⟩,hslot⟩|⟨D,hD,hG,B,hB,hBg,s,hs,r,hr,⟨hr1,hr2⟩,hv',H⟩
      · change d≤g at hdg
        change d≠g at hdgn
        have hdg':d<g := by omega
        change g=d+e at hge
        have hBp:B=2^e := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hBg)
        change v=A+l at hv'
        have hl':v-2^d=l := by omega
        change r≤B at hr1
        change r≠B at hr2
        have hr':r<B := by omega
        rw [if_pos hdg',show g-d=e by omega,←hBp,hl']
        apply List.any_eq_true.mpr
        refine ⟨r,List.mem_range.mpr hr',?_⟩
        refine (slotAt_exact q hq0 _ _ _ _ _ _ _ ?_).mp hslot
        exact hCh'
      · change d=g+D at hG
        have hBp:B=2^D := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hBg)
        change r≤B at hr1
        change r≠B at hr2
        have hr':r<B := by omega
        have hB0:0<B := by rw [hBp];exact Nat.two_pow_pos _
        change v=(P+s)*B+r at hv'
        have hdiv:v/B=P+s := by rw [hv',Nat.mul_comm (P+s) B,Nat.mul_add_div hB0,Nat.div_eq_of_lt hr',Nat.add_zero]
        rw [if_neg (by omega),show d-g=D by omega]
        dsimp only
        rw [←hBp,hdiv,show P+s-2^g=s by unfold P;omega]
        rcases H with hS|⟨⟨hs1,hs2⟩,j,hj,k,hk,⟨hk1,hk2⟩,hsjk,hN⟩
        · change s=(t+1)*q at hS;rw [if_pos hS]
        · change s≤(t+1)*q at hs1
          change s≠(t+1)*q at hs2
          change k≤q at hk1
          change k≠q at hk2
          have hk':k<q := by omega
          change s=j*q+k at hsjk
          have hj':s/q=j := by rw [hsjk,Nat.mul_comm j q,Nat.mul_add_div hq0,Nat.div_eq_of_lt hk',Nat.add_zero]
          have hk'':s%q=k := by rw [hsjk,Nat.mul_comm j q,Nat.mul_add_mod,Nat.mod_eq_of_lt hk']
          rw [if_neg hs2,if_pos (by omega),hj',hk'']
          refine (residueNodeAt_exact q hq _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_).mp hN
          · exact hk'
          · exact hD
          · exact hCh
          · exact hC0
  · rintro ⟨hv,H⟩
    refine ⟨⟨hv.le,hv.ne⟩,?_⟩
    by_cases h0:v=0
    · exact Or.inl h0
    · let d:=v.log2
      let A:=2^d
      have hb:= (Nat.log2_eq_iff h0).mp (show v.log2=d from rfl)
      have hAv:A≤v := hb.1
      have hva:v<2*A := by rw [pow_succ] at hb;change v<2*2^d;omega
      have hd:d≤3*h+g := by
        by_contra! hn
        have hh:=Nat.pow_le_pow_right (by decide:0<2) (show 3*h+g+1≤d by omega)
        rw [pow_succ] at hh
        change 2^d≤v at hAv
        unfold a at hv
        omega
      have hA:A≤C := (Nat.pow_le_pow_right (by decide) hd).trans hCa
      refine Or.inr ⟨d,hd,A,hA,?_,hAv,⟨hva.le,hva.ne⟩,?_⟩
      · exact (graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ _).mpr rfl)
      · unfold reverseValue at H
        rw [if_neg h0] at H
        change (if d<g then _ else _)=true at H
        by_cases hG:d<g
        · rw [if_pos hG] at H
          let e:=g-d
          let B:=2^e
          let l:=v-A
          have hge:g=d+e := by unfold e;omega
          have hB:B≤C := (Nat.pow_le_pow_right (by decide) (by unfold e;omega:e≤g)).trans hCg
          have hl:l≤v := Nat.sub_le _ _
          have hvl:v=A+l := by unfold l;omega
          obtain ⟨r,hr,hslot⟩:=List.any_eq_true.mp H
          have hr':r<B := List.mem_range.mp hr
          refine Or.inl ⟨⟨hG.le,hG.ne⟩,e,(show e≤g from Nat.sub_le _ _),hge,B,hB,?_,l,hl,hvl,r,hr'.le,⟨hr'.le,hr'.ne⟩,?_⟩
          · exact (graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ _).mpr rfl)
          · refine (slotAt_exact q hq0 _ _ _ _ _ _ _ ?_).mpr hslot
            exact hCh'
        · rw [if_neg hG] at H
          let D:=d-g
          let B:=2^D
          let s:=v/B-P
          let r:=v%B
          have hD:D≤3*h := by unfold D;omega
          have hB0:0<B := Nat.two_pow_pos _
          have hB:B≤C := (Nat.pow_le_pow_right (by decide) hD).trans hCh
          have hPB:P*B=A := by unfold P B D A;rw [←pow_add,show g+(d-g)=d by omega]
          have hl:P≤v/B := (Nat.le_div_iff_mul_le hB0).mpr (by rw [hPB];exact hAv)
          have hs:s≤v := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
          have hr:r<B := Nat.mod_lt _ hB0
          have hv':v=(P+s)*B+r := by
            have hh:=Nat.mod_add_div v B
            have he:P+s=v/B := by unfold s;omega
            rw [he,Nat.mul_comm];omega
          refine Or.inr ⟨D,hD,(show d=g+D by unfold D;omega),B,hB,?_,s,hs,r,hr.le,⟨hr.le,hr.ne⟩,hv',?_⟩
          · exact (graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ _).mpr rfl)
          · change (if s=(t+1)*q then true else if s<(t+1)*q then residueNumericRead q (S 0) (s/q) h (s%q) v D else false)=true at H
            by_cases hS:s=(t+1)*q
            · exact Or.inl hS
            · rw [if_neg hS] at H
              by_cases hT:s<(t+1)*q
              · rw [if_pos hT] at H
                let j:=s/q
                let k:=s%q
                have hj:j≤t := by have hh:j<t+1:=(Nat.div_lt_iff_lt_mul hq0).mpr hT;omega
                have hk:k<q := Nat.mod_lt _ hq0
                have he:s=j*q+k := by have hh:=Nat.mod_add_div s q;change k+q*j=s at hh;rw [Nat.mul_comm] at hh;omega
                refine Or.inr ⟨⟨hT.le,hT.ne⟩,j,hj,k,hk.le,⟨hk.le,hk.ne⟩,he,?_⟩
                refine (residueNodeAt_exact q hq _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_).mpr H
                · exact hk
                · exact hD
                · exact hCh
                · exact hC0
              · simp [hT] at H

#print axioms reverseBody_exact
end
end PaperI.MFV
