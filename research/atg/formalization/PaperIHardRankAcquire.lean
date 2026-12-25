import PaperIIICNExponentStd
import PaperIHardJointTerminal

/-! Actual variable-width rank bits are bounded arithmetic, not an
additional advice string. Use the already kernel-checked pure numerical
exponent graph with powers bounded by q+1. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII PaperI.Native PaperI.NativeFormula
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNExponentStd
open PaperI.RankFormula
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem beBits_testBit (b x j : Nat) (hx : x<2^b) (hj:j<b) :
    (beBits b x).getD j false=x.testBit (b-1-j) := by
  induction b generalizing x j with
  | zero=>omega
  | succ b ih=>
    have hx' : x<2^b*2 := by rwa [←Nat.pow_succ]
    cases j with
    | zero=>
      simp only [beBits,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,Nat.add_sub_cancel,Nat.sub_zero]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      congr 1
      apply propext
      constructor
      · intro h
        have hp:0<2^b:=Nat.two_pow_pos _
        have h1:1≤x/(2^b) := (Nat.le_div_iff_mul_le hp).mpr (by simpa using h)
        have h2:x/(2^b)<2 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hx')
        have he:x/(2^b)=1 := by omega
        simp [he]
      · intro h
        by_contra! hneg
        rw [Nat.div_eq_of_lt hneg] at h
        simp at h
    | succ j=>
      have hj':j<b := by omega
      have he:b+1-1-(j+1)=b-1-j := by omega
      rw [he]
      by_cases h:2^b≤x
      · have hrem:x-2^b<2^b := by omega
        have hx'' : x=2^b+(x-2^b) := by omega
        simp only [beBits,h,if_true,List.getD_eq_getElem?_getD,List.getElem?_cons_succ]
        rw [←List.getD_eq_getElem?_getD,ih _ _ hrem hj']
        rw [hx'',Nat.testBit_two_pow_add_gt (by omega : b-1-j<b)]
        have hh : 2^b+(x-2^b)-2^b=x-2^b := by omega
        rw [hh]
      · simp only [beBits,h,if_false,List.getD_eq_getElem?_getD,List.getElem?_cons_succ]
        exact ih _ _ (by omega) hj'

/-- Bit with big-endian exponent e=b-1-j. All exponent-graph values and
arithmetic quotient/remainder witnesses are bounded by the unary header. -/
def rankBitAt (q b i j : E) : P :=
  existsN b fun e=>NativeFormula.and (eq (succ (add e j)) b)
    (existsN (succ q) fun p=>NativeFormula.and (GraphAt cnExp e p)
      (existsN i fun d=>existsN p fun r=>NativeFormula.and (lt r p)
        (eq i (add (mul (succ (mul (numeral 2) d)) p) r))))

def rankBitBody : Formula :=
  (let x:=free 0
   let q:=free 1
   let b:=free 2
   existsN (succ q) fun i=>existsN b fun j=>
     NativeFormula.and (lt j b)
       (NativeFormula.and (eq x (add (mul i b) j)) (rankBitAt q b i j))) 0

theorem rankBit_sem (q b i j : Nat) (hj:j<b) (hb:b=width q) (hi:i≤q+1) :
    (∃ e≤b,e+j+1=b∧∃ p≤q+1,p=2^e∧∃ d ≤ i,∃ r ≤ p,r<p∧i=(2*d+1)*p+r) ↔
    (beBits b i).getD j false=true := by
  have hx:i<2^b := by rw [hb]; exact hi.trans_lt (width_bound q)
  have he:b-1-j+j+1=b := by omega
  have hp : 2^(b-1-j)≤q+1 := by
    have hb' : b-1=(q+1).log2 := by simp [hb,width]
    calc
      2^(b-1-j)≤2^((q+1).log2) := Nat.pow_le_pow_right (by decide) (by omega)
      _≤q+1 := width_lower q
  rw [beBits_testBit b i j hx hj,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨e,he',he'',p,hp',rfl,d,hd,r,hr,hr',hi'⟩
    have heq:e=b-1-j := by omega
    subst e
    rw [hi',Nat.mul_comm (2*d+1) (2^(b-1-j)),Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt hr',Nat.add_zero]
    omega
  · intro h
    let p:=2^(b-1-j)
    have hp0:0<p := Nat.two_pow_pos _
    let d:=(i/p)/2
    let r:=i%p
    have hd : d ≤ i := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have hr:r<p := Nat.mod_lt _ hp0
    have hh:i/p=2*d+1 := by
      have hh:=Nat.mod_add_div (i/p) 2
      change i/p%2=1 at h
      rw [h] at hh
      dsimp [d]
      omega
    have hi':i=(2*d+1)*p+r := by
      have hdiv:=Nat.mod_add_div i p
      change i%p+p*(i/p)=i at hdiv
      rw [hh] at hdiv
      unfold r
      rw [Nat.mul_comm (2*d+1) p]
      omega
    exact ⟨b-1-j,by omega,he,p,hp,rfl,d,hd,r,hr.le,hr,hi'⟩

theorem rankBody_standard (q b x : Nat) (s : SEnv listModel) :
    Eval listModel (push x (fun j=>if j=0 then q else b)) s rankBitBody↔
      ∃ i≤q+1,∃ j<b,x=i*b+j∧
        (∃ e≤b,e+j+1=b∧∃ p≤q+1,p=2^e∧∃ d ≤ i,∃ r ≤ p,r<p∧i=(2*d+1)*p+r) := by
  simp only [rankBitBody,rankBitAt,existsN,NativeFormula.and,lt,eq,free,succ,add,mul,numeral,
    Eval,evalTerm,push,listModel,eval_natTerm_expanded,NativeFormula.one,Nat.succ_eq_add_one,Nat.one_ne_zero,if_false,if_true]
  constructor <;> intro h
  · obtain ⟨i,hi,j,_,⟨hj,hjne⟩,hx,e,he,heq,p,hp,hgraph,d,hd,r,hr,⟨hrlt,hrne⟩,hx'⟩:=h
    change j≤b at hj
    change j≠b at hjne
    change r≤p at hrlt
    change r≠p at hrne
    refine ⟨i,hi,j,by omega,hx,e,he,heq,p,hp,?_,d,hd,r,hr,by omega,?_⟩
    · exact (cnExp_standard_exact _ _ s).mp ((graphAt_eval _ _ _ _ _ _ _).mp hgraph)
    · omega
  · obtain ⟨i,hi,j,hj,hx,e,he,heq,p,hp,hgraph,d,hd,r,hr,hr',hx'⟩:=h
    refine ⟨i,hi,j,hj.le,⟨hj.le,hj.ne⟩,hx,e,he,heq,p,hp,?_,d,hd,r,hr,⟨hr'.le,hr'.ne⟩,?_⟩
    · exact (graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ s).mpr hgraph)
    · omega

#print axioms beBits_testBit
#print axioms rankBit_sem
#print axioms rankBody_standard
end
end PaperI.HardNative
