import Std
namespace ROOT2207
open Lean.Grind
variable {R : Type} [CommRing R]
def dot : (r:Nat) → (Fin r→R) → (Fin r→R) → R
 | 0, _, _ => 0
 | r+1, a,b => a 0*b 0+dot r (fun i=>a i.succ) (fun i=>b i.succ)
theorem dot_zero (r:Nat) (a:Fin r→R) : dot r a (fun _=>0)=0 := by
 induction r with
 | zero => rfl
 | succ r ih => simp [dot,ih];grind
theorem dot_add (r:Nat) (a b c:Fin r→R) :
    dot r a (fun i=>b i+c i)=dot r a b+dot r a c := by
 induction r with
 | zero => simp [dot];grind
 | succ r ih =>
   simp only [dot,ih];grind
theorem dot_scale (r:Nat) (a b:Fin r→R) (v:R) :
    dot r a (fun i=>v*b i)=v*dot r a b := by
 induction r with
 | zero => simp [dot];grind
 | succ r ih =>
   simp only [dot,ih];grind
def mix {W:Type} (v:W→Fin r→R) : List (R×W) → Fin r→R
 | [],_=>0
 | (c,w)::cs,i=>c*v w i+mix v cs i
def linEval {W:Type} (f:W→R) : List (R×W) → R
 | []=>0
 | (c,w)::cs=>c*f w+linEval f cs
theorem dot_mix {W:Type} (a:Fin r→R) (v:W→Fin r→R) (cs:List (R×W)) :
    dot r a (mix v cs)=linEval (fun w=>dot r a (v w)) cs := by
 induction cs with
 | nil => exact dot_zero r a
 | cons cw cs ih =>
   rcases cw with ⟨c,w⟩
   change dot r a (fun i=>c*v w i+mix v cs i)=c*dot r a (v w)+linEval (fun w=>dot r a (v w)) cs
   rw [dot_add,dot_scale,ih]
theorem linEval_zero {W:Type} (f:W→R) (cs:List (R×W))
    (h:∀ cw ∈ cs,f cw.2=0) : linEval f cs=0 := by
 induction cs with
 | nil => rfl
 | cons cw cs ih =>
   obtain ⟨c,w⟩:=cw
   have hz:=h (c,w) (by simp)
   have ht:=ih (fun z hz=>h z (by simp [hz]))
   change c*f w+linEval f cs=0
   change f w=0 at hz
   rw [hz,ht];grind

-- Actual generator columns hit every nonzero matrix row; no field
-- assumption, and no need to compute the generating set uniformly.
theorem actual_column_cover {F W:Type} (u:F→Fin r→R) (v:W→Fin r→R)
    (S:List W) (Val:F→W→Prop) (hSupport:∀ f w,dot r (u f) (v w)≠0→Val f w)
    (hSpan:∀ w,∃ cs:List (R×W), (∀ z∈cs,z.2∈S) ∧
      v w=mix v cs) (f:F) (w:W) (hNonzero:dot r (u f) (v w)≠0) :
    ∃ x∈S,Val f x := by
 classical
 obtain ⟨cs,hs,he⟩:=hSpan w
 by_cases hn : ∃ x∈S,Val f x
 · exact hn
 · have hzero:∀ z∈cs,dot r (u f) (v z.2)=0 := by
     intro z hz
     by_cases e : dot r (u f) (v z.2)=0
     · exact e
     · exact False.elim (hn ⟨z.2,hs z hz,hSupport f z.2 e⟩)
   rw [he,dot_mix] at hNonzero
   exact False.elim (hNonzero (linEval_zero _ _ hzero))

-- Elementary nilpotent Nakayama step, no field hypothesis.  The chosen
-- original columns span S modulo pS; lift to spanning S exactly.
theorem nilpotent_span_lift (p : R) (n r : Nat) (S T : (Fin r→R)→Prop)
    (hNil : p^n=0) (hz : T (fun _=>0))
    (hadd : ∀ a b,T a→T b→T (fun i=>a i+b i))
    (hscale : ∀ c a,T a→T (fun i=>c*a i))
    (hdecomp : ∀ b,S b→∃ c d,T c ∧ S d ∧ b=(fun i=>c i+p*d i))
    (v : Fin r→R) (hv : S v) : T v := by
 have aux (k:Nat) : ∃ a b,T a ∧ S b ∧ v=(fun i=>a i+p^k*b i) := by
   induction k with
   | zero =>
     refine ⟨(fun _=>0),v,hz,hv,?_⟩
     funext i
     change v i=0+p^0*v i
     grind
   | succ k ih =>
     obtain ⟨a,b,ha,hb,e⟩:=ih
     obtain ⟨c,d,hc,hd,eb⟩:=hdecomp b hb
     refine ⟨(fun i=>a i+p^k*c i),d,hadd a _ ha (hscale _ _ hc),hd,?_⟩
     funext i
     have ea:=congrFun e i
     have ebi:=congrFun eb i
     change v i=a i+p^k*b i at ea
     change b i=c i+p*d i at ebi
     change v i=a i+p^k*c i+p^(k+1)*d i
     rw [Semiring.pow_succ]
     grind
 obtain ⟨a,b,ha,_,e⟩:=aux n
 have he : v=a := by
   funext i
   have ei:=congrFun e i
   change v i=a i+p^n*b i at ei
   rw [hNil] at ei
   grind
 exact he.symm ▸ ha

-- Natural lift of factor coefficients, prior to any entrywise reduction.
def ndot : (r:Nat) → (Fin r→Nat) → (Fin r→Nat) → Nat
 | 0,_,_=>0
 | r+1,a,b=>a 0*b 0+ndot r (fun i=>a i.succ) (fun i=>b i.succ)
theorem ndot_bound (r M:Nat) (a b:Fin r→Nat) (ha:∀ i,a i≤M) (hb:∀ i,b i≤M) :
    ndot r a b ≤ r*(M*M) := by
 induction r with
 | zero => simp [ndot]
 | succ r ih =>
   have h0:=Nat.mul_le_mul (ha 0) (hb 0)
   have h1:=ih (fun i=>a i.succ) (fun i=>b i.succ) (fun i=>ha i.succ) (fun i=>hb i.succ)
   simp only [ndot,Nat.succ_mul]
   omega
theorem scaled_congruence (a M:Nat) :
    a=M*(a/M)+a%M := by
 exact (Nat.mod_add_div a M).symm.trans (Nat.add_comm (a%M) (M*(a/M)))
-- Growth of the generated additive subgroup charged in actual bits.
theorem greedy_budget (n bits:Nat) (h:2^n≤2^bits) : n≤bits := by
 exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
theorem half_exact_when_coarse (u M N:Nat) (_hN:0<N) (hm:M<16*N)
    (he:16*N*u≤M) : u=0 := by
 by_cases h : u=0
 · exact h
 · have h1:1≤u := by omega
   have h2:=Nat.mul_le_mul_left (16*N) h1
   simp at h2
   omega
#print axioms dot_zero
#print axioms dot_add
#print axioms dot_scale
#print axioms dot_mix
#print axioms linEval_zero
#print axioms actual_column_cover
#print axioms nilpotent_span_lift
#print axioms ndot_bound
#print axioms scaled_congruence
#print axioms greedy_budget
#print axioms half_exact_when_coarse
end ROOT2207
