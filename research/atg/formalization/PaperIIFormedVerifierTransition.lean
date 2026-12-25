import PaperIIFormedVerifierStep
/-! Numerical graph correctness against the existing actual binary
buffered CNF parser (including malformed tokens and empty formula).
The mixed-radix state must be the genuine current state; no guessed
state or supplied verdict can influence the next value. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace ATG.PaperII.FormedVerifierTransition
open PaperI.Native ATG.PaperII.LiteralVerifier ATG.PaperII.FormedVerifierStep
open PaperI.NativeFormula ATG.TwoSorted
abbrev Bits := PaperI.Native.Bits

theorem natbit (n : Nat) (hn:n≤1) : bitNat (decide (n=1))=n := by
  by_cases h:n=1
  · simp [h,bitNat]
  · have hz:n=0:=by omega
    simp [hz,bitNat]

theorem bit_exact (x : Bool) (v : Nat) (hv:v≤1) :
    (x=true↔v=1) ↔ v=bitNat x := by
  cases x <;> simp [bitNat] <;> omega

theorem literal_at (a : Bits) (n m : Nat) (hn:0<n) (hl:n≤a.length) :
    (∃ j≤a.length,j+1=n ∧ ((mark a).getD j false=true ↔ m=2)) ↔
      (a.getD (n-1) false == decide (m=2))=true := by
  constructor
  · rintro ⟨j,hj,hje,hbit⟩
    have he:j=n-1:=by omega
    subst j
    rw [mark_getD_data (by omega : n-1<a.length)] at hbit
    cases he:a.getD (n-1) false <;> simp_all
  · intro h
    refine ⟨n-1,by omega,by omega,?_⟩
    rw [mark_getD_data (by omega : n-1<a.length)]
    cases he:a.getD (n-1) false <;> simp_all

theorem token_spec_actual (a : Bits) (s : S) (v k : Nat) :
    tokenSpec a s.n s.mode (bitNat s.hit) (bitNat s.wide) v a.length k ↔
      k=index ⟨tok a s v,0⟩ := by
  rcases s with ⟨n,m,h,w⟩
  classical
  simp only [tokenSpec,muxS,mux_truth]
  have hh1 : (bitNat h=1) ↔ h=true := by cases h <;> decide
  have hw1 : (bitNat w=1) ↔ w=true := by cases w <;> decide
  simp only [hh1,hw1]
  unfold tok index
  by_cases h1:m=0∧v=0
  · simp only [h1,if_true]; simp [bitNat]
  · simp only [h1,if_false]
    by_cases h2:m=1∧v=1∧h=true
    · simp only [h2,if_true]; simp [bitNat]
    · simp only [h2,if_false]
      by_cases h3:m=1∧(v=2∨v=3)
      · simp only [h3,if_true]; simp [bitNat]
      · simp only [h3,if_false]
        by_cases h4:(m=2∨m=3)∧v=4∧n<a.length
        · simp only [h4,if_true]; simp [bitNat]
        · simp only [h4,if_false]
          by_cases h5:(m=2∨m=3)∧v=5∧0<n∧n≤a.length
          · simp only [h5,if_true]
            have he:=literal_at a n m h5.2.2.1 h5.2.2.2
            simp only [he, true_and, if_true]
            cases h <;> cases w <;>
              cases hb:(a.getD (n-1) false == decide (m=2)) <;>
              by_cases hw:n=a.length <;>
              simp [bitNat,hb,hw]
          · simp only [h5,if_false]; simp [bad,bitNat]

/-- The innermost numerical transition test exactly targets the
computed next index of readBit. -/
def fieldStep (a : Bits) (s : B) (x : Bool) (next : Nat) : Prop :=
    let n:=s.s.n
    let m:=s.s.mode
    let h:=bitNat s.s.hit
    let w:=bitNat s.s.wide
    let p:=s.phase
    let v0:=bitNat x
    muxS (p=0) (next=140*n+28*m+14*h+7*w+(1+v0))
      (muxS (p=1) (next=140*n+28*m+14*h+7*w+(3+v0))
        (muxS (p=2) (next=140*n+28*m+14*h+7*w+(5+v0))
          (∃ v≤7,v+6=2*p+v0 ∧ tokenSpec a n m h w v a.length next)))

theorem field_step_actual (a : Bits) (s : B) (x : Bool) (next : Nat) (hs:bb a s) :
    fieldStep a s x next ↔ next=index (readBit a s x) := by
  classical
  unfold fieldStep
  simp only [muxS,mux_truth]
  by_cases h0:s.phase=0
  · simp [h0,readBit,index]
  · by_cases h1:s.phase=1
    · simp [h0,h1,readBit,index]
    · by_cases h2:s.phase=2
      · simp [h0,h1,h2,readBit,index]
      · have hp:s.phase≥3:=by omega
        have hp':s.phase<7:=hs.2
        have hlt:¬s.phase<3:=by omega
        simp only [h0,h1,h2,if_false,readBit,hlt]
        let v:=2*(s.phase-3)+bitNat x
        have hv:v≤7:=by
          dsimp [v]
          cases x <;> simp [bitNat] <;> omega
        have hve:v+6=2*s.phase+bitNat x:=by dsimp [v]; omega
        constructor
        · rintro ⟨u,hu,he,ht⟩
          have heu:u=v:=by omega
          subst u
          exact (token_spec_actual a s.s v next).mp ht
        · intro h
          exact ⟨v,hv,hve,(token_spec_actual a s.s v next).mpr h⟩

theorem step_spec_actual (a F : Bits) (s : B) (i next : Nat) (hs:bb a s) :
    stepSpec a F (index s) next a.length i ↔
      next=index (readBit a s ((mark F).getD i false)) := by
  constructor
  · rintro ⟨n,hn,m,hm,h,hh,w,hw,p,hp,x,hx,he,hxbit,hstep⟩
    let s' : B:=⟨⟨n,m,decide (h=1),decide (w=1)⟩,p⟩
    have hs':bb a s':=by change (n≤a.length ∧ m<5) ∧ p<7; omega
    have he':index s'=index s:=by
      unfold index
      change 140*n+28*m+14*bitNat (decide (h=1))+7*bitNat (decide (w=1))+p=_
      rw [natbit h hh,natbit w hw]
      exact he.symm
    have hb:s'=s:=by rw [←decode_index a s' hs',←decode_index a s hs,he']
    have hx':x=bitNat ((mark F).getD i false):=(bit_exact _ _ hx).mp hxbit
    have hstep':fieldStep a s' ((mark F).getD i false) next:=by
      unfold fieldStep
      change muxS (p=0) (next=140*n+28*m+14*bitNat (decide (h=1))+7*bitNat (decide (w=1))+(1+bitNat ((mark F).getD i false)))
        (muxS _ _ (muxS _ _ _))
      simp only [s',natbit h hh,natbit w hw,←hx']
      exact hstep
    rw [hb] at hstep'
    exact (field_step_actual a s _ next hs).mp hstep'
  · intro h
    have hbit (b : Bool):bitNat b≤1:=by cases b<;> decide
    refine ⟨s.s.n,hs.1.1,s.s.mode,by have:=hs.1.2;omega,
      bitNat s.s.hit,hbit _,bitNat s.s.wide,hbit _,s.phase,by have:=hs.2;omega,
      bitNat ((mark F).getD i false),hbit _,rfl,?_,?_⟩
    · exact (bit_exact _ _ (hbit _)).mpr rfl
    · exact (field_step_actual a s _ next hs).mpr h

theorem step_formula_actual (a F : Bits) (s : B) (i next : Nat) (hs:bb a s) :
    Eval listModel (stepEnv (index s) next a.length i) (stepStrings F a) stepFormula ↔
      next=index (readBit a s ((mark F).getD i false)) :=
  (step_formula_exact a F _ _ _ _).trans (step_spec_actual a F s i next hs)

#print axioms natbit
#print axioms bit_exact
#print axioms literal_at
#print axioms token_spec_actual
#print axioms field_step_actual
#print axioms step_spec_actual
#print axioms step_formula_actual
end ATG.PaperII.FormedVerifierTransition
