import PaperIIIModSyntax
import V0Syntax

namespace ATGPaperIIIModEntail
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModSyntax

/-- Actual universal closure of every bounded sentence valid in the standard
    number/string model. This additional base is explicitly distinguished
    from bare V0: no full existential-string sentence is admitted. -/
def TrueBounded (M : Model) : Prop :=
  ∀ p : Formula, (∀ n : NEnv listModel, ∀ s : SEnv listModel, Eval listModel n s p) →
    ∀ n : NEnv M, ∀ s : SEnv M,Eval M n s p

def carryBit (m : Nat) (j r : E) : P :=
  or (eq j r) (and (lt j r) (and (bit j 0) (bit (addr m j (numeral (m-1))) 1)))

def carrySpec (m : Nat) : Formula :=
  let r := free 0
  let b := succ r
  (and (le (len 2) b)
    (all b fun j=>imp (lt j b) (iff (bit j 2) (carryBit m j r)))) 0

def combineBit (m p : Nat) (j r : E) : P :=
  or (eq j (mul (succ r) (numeral (m*p))))
    (existsN r fun i=>
      existsN (numeral m) fun a=>
        existsN (numeral p) fun b=>
          and (lt a (numeral m)) (and (lt b (numeral p))
            (and (eq j (add (addr (m*p) i a) (mul (numeral m) b)))
              (and (bit (addr m i a) 1) (bit (addr p i b) 3)))))

def combineSpec (m p : Nat) : Formula :=
  let r := free 0
  let w := succ (mul (succ r) (numeral (m*p)))
  (and (le (len 4) w)
    (all w fun j=>imp (lt j w) (iff (bit j 4) (combineBit m p j r)))) 0

def modAt (m x z : Nat) : Formula :=
  subBound NTerm.var (fun i=>if i=0 then x else z) (modFormula m)

def modal (m : Nat) : FullFormula := .someS (.bounded (modAt m 1 0))

theorem scoped_mod (m : Nat) : formulaScoped 1 2 (modFormula m) := by
  simp [modFormula,addr,nextRel,formulaScoped,termScoped,
    all,existsN,free,len,eq,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,natTerm_scoped]

theorem modAt_eval (m x z : Nat) (hm : 0<m) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (modAt m x z) ↔ ModLocal m (n 0) (s x) (s z) := by
  rw [modAt,eval_subBound]
  rw [formula_local (modFormula m) (scoped_mod m)
    (n':=fun _=>n 0) (s':=fun i=>if i=0 then s x else s z)]
  · exact modFormula_semantics m _ _ _ hm
  · intro i hi
    have h : i=0 := by omega
    subst i; rfl
  · intro i hi
    change s (if i=0 then x else z)=_
    by_cases h : i=0 <;> simp [h]

def CarryLocal (m r : Nat) (X Z C : List Bool) : Prop :=
  C.length≤r+1 ∧ ∀ j<r+1,bitAt C j ↔ j=r ∨ (j<r ∧ bitAt X j ∧ bitAt Z (j*m+(m-1)))

theorem carrySpec_eval (m : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (carrySpec m) ↔ CarryLocal m (n 0) (s 0) (s 1) (s 2) := by
  simp [carrySpec,carryBit,CarryLocal,addr,listModel,Eval,evalTerm,push,
    all,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,
    add,mul,one,succ,numeral,eval_natTerm_expanded,bitAt,Nat.lt_iff_le_and_ne,and_imp]
  intro _
  constructor
  · intro H
    exact fun j hj hn=>⟨(H j hj hn).1,(H j hj hn).2⟩
  · intro H
    exact fun j hj hn=>⟨(H j hj hn).mp,(H j hj hn).mpr⟩

theorem carryLocal_eq (m r : Nat) (X Z C : List Bool) (H : CarryLocal m r X Z C) :
    C=carryWord m r X Z := by
  have hmarker := (H.2 r (by omega)).mpr (Or.inl rfl)
  have hlt : r<C.length := by
    by_cases hn : r<C.length
    · exact hn
    · have he : C.getD r false=false := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
        rfl
      exact False.elim (Bool.false_ne_true (he.symm.trans hmarker))
  have hbound := H.1
  have hlen : C.length=r+1 := by omega
  apply bits_eq_of_getD
  · rw [hlen]; simp [carryWord,PaperI.Native.mark]
  · intro j hj
    have hj' : j<r+1 := by omega
    by_cases he : j=r
    · subst j
      have hbit : (carryWord m r X Z).getD r false=true := by
        simp [carryWord,PaperI.Native.mark,List.getD_eq_getElem?_getD]
      exact hmarker.trans hbit.symm
    · have hjr : j<r := by omega
      have hd := carryWord_data m r X Z ⟨j,hjr⟩
      change (carryWord m r X Z).getD j false=(X.getD j false && Z.getD (j*m+(m-1)) false) at hd
      rw [hd]
      apply Bool.eq_iff_iff.mpr
      change bitAt C j ↔ _
      rw [H.2 j hj']
      simp [he,hjr,bitAt]

def CombineLocal (m p r : Nat) (Z V W : List Bool) : Prop :=
  let A := (r+1)*(m*p)
  W.length≤A+1 ∧ ∀ j<A+1,bitAt W j ↔
    j=A ∨ ∃ i≤r,∃ a<m,∃ b<p,
      j=i*(m*p)+a+m*b ∧ bitAt Z (i*m+a) ∧ bitAt V (i*p+b)

theorem combineSpec_eval (m p : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (combineSpec m p) ↔ CombineLocal m p (n 0) (s 1) (s 3) (s 4) := by
  simp [combineSpec,combineBit,CombineLocal,addr,listModel,Eval,evalTerm,push,
    all,existsN,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,
    add,mul,one,succ,numeral,eval_natTerm_expanded,bitAt,Nat.lt_iff_le_and_ne,and_imp]
  intro _
  constructor
  · intro H j hj hn
    constructor
    · intro hh
      rcases (H j hj hn).1 hh with h|⟨i,hi,a,ha,b,hb,hha,hhb,hj,hz,hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,a,hha,b,hhb,hj,hz,hv⟩
    · intro hh
      apply (H j hj hn).2
      rcases hh with h|⟨i,hi,a,ha,b,hb,hj,hz,hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,a,ha.1,b,hb.1,ha,hb,hj,hz,hv⟩
  · intro H j hj hn
    constructor
    · intro hh
      rcases (H j hj hn).mp hh with h|⟨i,hi,a,ha,b,hb,hj,hz,hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,a,ha.1,b,hb.1,ha,hb,hj,hz,hv⟩
    · intro hh
      apply (H j hj hn).mpr
      rcases hh with h|⟨i,hi,a,ha,b,hb,hha,hhb,hj,hz,hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,a,hha,b,hhb,hj,hz,hv⟩

theorem rect_bound (k i r z : Nat) (hi : i≤r) (hz : z<k) :
    i*k+z<(r+1)*k := by
  have H := Nat.mul_le_mul_right k (show i+1≤r+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at H
  omega

theorem rect_unique (k i j a b : Nat) (hk : 0<k) (ha : a<k) (hb : b<k)
    (h : i*k+a=j*k+b) : i=j ∧ a=b := by
  have hi : (i*k+a)/k=i := by rw [Nat.mul_comm i k,Nat.mul_add_div hk,Nat.div_eq_of_lt ha,Nat.add_zero]
  have hj : (j*k+b)/k=j := by rw [Nat.mul_comm j k,Nat.mul_add_div hk,Nat.div_eq_of_lt hb,Nat.add_zero]
  have he : i=j := hi.symm.trans ((congrArg (fun n=>n/k) h).trans hj)
  subst j
  exact ⟨rfl,by omega⟩

theorem prefix_cast_rows {p r : Nat} {xs ys : Fin r→Bool} (he : xs=ys)
    (P : ATGPaperIIITrace.Prefix p r xs) (j : Fin (r+1)) :
    ((he ▸ P : ATGPaperIIITrace.Prefix p r ys).row j).val=(P.row j).val := by
  cases he; rfl

theorem combineLocal_correct (m p r : Nat) (hm : 0<m) (hp : 0<p)
    (X Z C V W : List Bool)
    (hZ : ModLocal m r X Z) (hC : CarryLocal m r X Z C)
    (hV : ModLocal p r C V) (hW : CombineLocal m p r Z V W) :
    ModLocal (m*p) r X W := by
  obtain ⟨P,hP⟩ := modLocal_prefix_exact hZ
  obtain ⟨Q,hQ⟩ := modLocal_prefix_exact hV
  have hCE := carryLocal_eq m r X Z C hC
  have he : inputBits C r=ATGPaperIIITrace.carry P := by rw [hCE,carryWord_correct P hm hP]
  let Q' : ATGPaperIIITrace.Prefix p r (ATGPaperIIITrace.carry P) := he ▸ Q
  have hQ' : ∀ j : Fin (r+1), (Q'.row j).val=(Q.row j).val := by
    intro j; exact prefix_cast_rows he Q j
  let R := ATGPaperIIITrace.combine hm hp P Q'
  have hrow : ∀ i : Fin (r+1),∀ z<m*p,bitAt W (i.val*(m*p)+z) ↔ (R.row i).val=z := by
    intro i z hz
    have hlt := rect_bound (m*p) i.val r z (by omega) hz
    rw [hW.2 _ (by omega)]
    constructor
    · rintro (h|⟨j,hj,a,ha,b,hb,haddr,hz',hv⟩)
      · omega
      · have hbd := ATGPaperIIITrace.combined_bound ha hb
        have haddr' : i.val*(m*p)+z=j*(m*p)+(a+m*b) := by omega
        obtain ⟨hij,hvz⟩ := rect_unique (m*p) i.val j z (a+m*b) (Nat.mul_pos hm hp) hz hbd haddr'
        subst j
        have ha' := (hP i a ha).mp hz'
        have hb' := (hQ i b hb).mp hv
        change (P.row i).val+m*(Q'.row i).val=z
        rw [hQ',ha',hb']
        exact hvz.symm
    · intro h
      let a := (P.row i).val
      let b := (Q.row i).val
      have ha : a<m := (P.row i).isLt
      have hb : b<p := (Q.row i).isLt
      have hz' : a+m*b=z := by
        change (P.row i).val+m*(Q'.row i).val=z at h
        rw [hQ'] at h
        exact h
      exact Or.inr ⟨i.val,by omega,a,ha,b,hb,by omega,
        (hP i a ha).mpr rfl,(hQ i b hb).mpr rfl⟩
  let A := (r+1)*(m*p)
  have hmkr : bitAt W A := (hW.2 A (by omega)).mpr (Or.inl rfl)
  have hbnd := hW.1
  have hWlen : W.length=A+1 := by
    have hlt : A<W.length := by
      by_cases hn : A<W.length
      · exact hn
      · have he' : W.getD A false=false := by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
          rfl
        exact False.elim (Bool.false_ne_true (he'.symm.trans hmkr))
    dsimp [A] at hlt ⊢
    omega
  refine ⟨hWlen,hmkr,?_,?_,?_⟩
  · have H := (hrow ⟨0,by omega⟩ 0 (Nat.mul_pos hm hp)).mpr R.init
    simpa using H
  · intro i hi
    let j : Fin (r+1) := ⟨i,by omega⟩
    exact ⟨(R.row j).val,(R.row j).isLt,fun z hz=>hrow j z hz⟩
  · intro i hi a ha b hb h1 h2
    let j : Fin r := ⟨i,hi⟩
    have hA := (hrow j.castSucc a ha).mp h1
    have hB := (hrow j.succ b hb).mp h2
    have hu := R.update j
    simpa [hA,hB,inputBits] using hu

def compositionMatrix (m p : Nat) : Formula :=
  .implies (.and (modAt m 0 1)
    (.and (carrySpec m) (.and (modAt p 2 3) (combineSpec m p)))) (modAt (m*p) 0 4)

theorem composition_standard (m p : Nat) (hm : 0<m) (hp : 0<p) :
    ∀ n : NEnv listModel,∀ s : SEnv listModel,Eval listModel n s (compositionMatrix m p) := by
  intro n s
  simp only [compositionMatrix,Eval]
  rintro ⟨hZ,hC,hV,hW⟩
  apply (modAt_eval _ _ _ (Nat.mul_pos hm hp) n s).mpr
  exact combineLocal_correct m p (n 0) hm hp (s 0) (s 1) (s 2) (s 3) (s 4)
    ((modAt_eval _ _ _ hm n s).mp hZ) ((carrySpec_eval _ n s).mp hC)
    ((modAt_eval _ _ _ hp n s).mp hV) ((combineSpec_eval _ _ n s).mp hW)

universe u
def env5 {α : Type u} (X Z C V W : α) : Nat→α :=
  fun i=>if i=0 then X else if i=1 then Z else if i=2 then C else if i=3 then V else W

theorem comprehension_of_satisfies (M : Model) (H : Satisfies M V0.Axiom) :
    V0.Comprehension M := by
  intro p n s b
  let n' := push b n
  -- Use bound variable 0, shift each old free numeric index to make room.
  -- A direct term-bound schema yields the original n when b is term-valued;
  -- here arbitrary model b is inserted as an extra parameter.
  let p' := subBound (fun i=>if i=0 then .var 0 else .var (i+1)) id p
  have h := (V0.comp_semantics M p' (.var 0) n' s).mp
    (H _ (V0.Axiom.compOf (.var 0) p') n' s)
  obtain ⟨z,hz,hb⟩ := h
  refine ⟨z,hz,?_⟩
  intro j hj
  have he := hb j hj
  rw [eval_subBound] at he
  have henv : subNEnv M (push j n') s (fun i=>if i=0 then .var 0 else .var (i+1))=push j n := by
    funext i
    cases i <;> rfl
  rw [henv] at he
  exact he

def numValue (M : Model) : Nat→M.Num
  | 0=>M.zero
  | a+1=>M.add (numValue M a) M.one

theorem evalNatTerm_generic (M : Model) (a : Nat) (n : NEnv M) (s : SEnv M) :
    evalTerm M n s (natTerm a)=numValue M a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [natTerm,evalTerm,numValue,ih]

theorem carry_build (M : Model) (H : Satisfies M V0.Axiom) (m : Nat)
    (n : NEnv M) (X Z : M.Str) :
    ∃ C,∀ V W,Eval M n (env5 X Z C V W) (carrySpec m) := by
  let b := M.add (n 0) M.one
  obtain ⟨C,hc,he⟩ := comprehension_of_satisfies M H
    ((carryBit m (free 0) (free 1)) 0) n (env5 X Z X X X) b
  refine ⟨C,?_⟩
  intro V W
  simp only [carrySpec,carryBit,addr,env5,Eval,evalTerm,push,all,free,len,eq,le,lt,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,add,mul,one,succ,numeral] at he ⊢
  simp [evalNatTerm_generic] at he ⊢
  refine ⟨hc,?_⟩
  intro j hle hlt
  exact ⟨(he j hle hlt).mp,(he j hle hlt).mpr⟩

theorem combine_build (M : Model) (H : Satisfies M V0.Axiom) (m p : Nat)
    (n : NEnv M) (X Z C V : M.Str) :
    ∃ W,Eval M n (env5 X Z C V W) (combineSpec m p) := by
  let s := env5 X Z C V X
  let b := M.add (M.mul (M.add (n 0) M.one) (evalTerm M n s (natTerm (m*p)))) M.one
  obtain ⟨W,hw,he⟩ := comprehension_of_satisfies M H
    ((combineBit m p (free 0) (free 1)) 0) n s b
  refine ⟨W,?_⟩
  simp only [combineSpec,combineBit,addr,env5,s,Eval,evalTerm,push,all,existsN,free,len,eq,le,lt,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,add,mul,one,succ,numeral] at he ⊢
  simp [evalNatTerm_generic,b] at hw he ⊢
  refine ⟨hw,?_⟩
  intro j hle hlt
  exact ⟨(he j hle hlt).mp,(he j hle hlt).mpr⟩

theorem modAt_general (M : Model) (m x z : Nat) (n : NEnv M) (s : SEnv M) :
    Eval M n s (modAt m x z) ↔ Eval M n (fun i=>if i=0 then s x else s z) (modFormula m) := by
  rw [modAt,eval_subBound]
  apply formula_local (modFormula m) (scoped_mod m)
  · intro i hi; rfl
  · intro i hi
    change s (if i=0 then x else z)=_
    by_cases h : i=0 <;> simp [h]

theorem modality_get (M : Model) (m : Nat)
    (H : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (modal m))
    (n : NEnv M) (X : M.Str) :
    ∃ Z,Eval M n (fun i=>if i=0 then X else Z) (modFormula m) := by
  obtain ⟨Z,hZ⟩ := H n (fun _=>X)
  exact ⟨Z,(modAt_general M m 1 0 n (push Z (fun _=>X))).mp hZ⟩

/-- Genuine semantic implication in an arbitrary model satisfying actual
    V0 axioms and the explicit bounded-true base. Two actual modular
    witnesses supplied by the hypotheses, two genuine comprehension
    instances produce carry and combined rows. -/
theorem compose_models (M : Model) (m p : Nat) (hm : 0<m) (hp : 0<p)
    (HV : Satisfies M V0.Axiom) (HT : TrueBounded M)
    (H1 : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (modal m))
    (H2 : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (modal p)) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (modal (m*p)) := by
  intro n s
  let X := s 0
  obtain ⟨Z,hZ⟩ := modality_get M m H1 n X
  obtain ⟨C,hC⟩ := carry_build M HV m n X Z
  obtain ⟨V,hV⟩ := modality_get M p H2 n C
  obtain ⟨W,hW⟩ := combine_build M HV m p n X Z C V
  have h := HT (compositionMatrix m p) (composition_standard m p hm hp) n (env5 X Z C V W)
  have hZ' : Eval M n (env5 X Z C V W) (modAt m 0 1) :=
    (modAt_general M m 0 1 n _).mpr hZ
  have hV' : Eval M n (env5 X Z C V W) (modAt p 2 3) :=
    (modAt_general M p 2 3 n _).mpr hV
  change _ → Eval M n (env5 X Z C V W) (modAt (m*p) 0 4) at h
  have hR := h ⟨hZ',hC V W,hV',hW⟩
  refine ⟨W,?_⟩
  exact (modAt_general M (m*p) 1 0 n (push W s)).mpr
    ((modAt_general M (m*p) 0 4 n (env5 X Z C V W)).mp hR)

theorem power_models (M : Model) (p e : Nat) (hp : 0<p)
    (HV : Satisfies M V0.Axiom) (HT : TrueBounded M)
    (H : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (modal p)) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (modal (p^(e+1))) := by
  induction e with
  | zero => simpa using H
  | succ e ih =>
    rw [Nat.pow_succ p (e+1)]
    exact compose_models M (p^(e+1)) p (Nat.pow_pos hp) hp HV HT ih H

def projBit (m d : Nat) (j r : E) : P :=
  or (eq j (mul (succ r) (numeral d)))
    (existsN r fun i=>existsN (numeral m) fun a=>existsN (numeral d) fun z=>
      and (lt a (numeral m)) (and (lt z (numeral d))
        (and (eq j (addr d i z))
          (and (bit (addr m i a) 1)
            (existsN (numeral m) fun h=>eq a (add (mul h (numeral d)) z))))))

def projSpec (m d : Nat) : Formula :=
  let r := free 0
  let w := succ (mul (succ r) (numeral d))
  (and (le (len 2) w)
    (all w fun j=>imp (lt j w) (iff (bit j 2) (projBit m d j r)))) 0

def ProjLocal (m d r : Nat) (Z W : List Bool) : Prop :=
  let A := (r+1)*d
  W.length≤A+1 ∧ ∀ j<A+1,bitAt W j ↔
    j=A ∨ ∃ i≤r,∃ a<m,∃ z<d,
      j=i*d+z ∧ bitAt Z (i*m+a) ∧ ∃ h≤m,a=h*d+z

theorem projSpec_eval (m d : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (projSpec m d) ↔ ProjLocal m d (n 0) (s 1) (s 2) := by
  simp [projSpec,projBit,ProjLocal,addr,listModel,Eval,evalTerm,push,
    all,existsN,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,
    add,mul,one,succ,numeral,eval_natTerm_expanded,bitAt,Nat.lt_iff_le_and_ne,and_imp]
  intro _
  constructor
  · intro H j hj hn
    constructor
    · intro hh
      rcases (H j hj hn).1 hh with h|⟨i,hi,a,ha,z,hz,hha,hhz,hj,hz',hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,a,hha,z,hhz,hj,hz',hv⟩
    · intro hh
      apply (H j hj hn).2
      rcases hh with h|⟨i,hi,a,ha,z,hz,hj,hz',hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,a,ha.1,z,hz.1,ha,hz,hj,hz',hv⟩
  · intro H j hj hn
    constructor
    · intro hh
      rcases (H j hj hn).mp hh with h|⟨i,hi,a,ha,z,hz,hj,hz',hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,a,ha.1,z,hz.1,ha,hz,hj,hz',hv⟩
    · intro hh
      apply (H j hj hn).mpr
      rcases hh with h|⟨i,hi,a,ha,z,hz,hha,hhz,hj,hz',hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,a,hha,z,hhz,hj,hz',hv⟩

theorem projLocal_correct (m d r : Nat) (hd : 0<d) (hdvd : d∣m)
    (X Z W : List Bool) (hZ : ModLocal m r X Z) (hW : ProjLocal m d r Z W) :
    ModLocal d r X W := by
  obtain ⟨P,hP⟩ := modLocal_prefix_exact hZ
  let R := ATGPaperIIITrace.project hd hdvd P
  have hrow : ∀ i : Fin (r+1),∀ z<d,bitAt W (i.val*d+z) ↔ (R.row i).val=z := by
    intro i z hz
    have hlt := rect_bound d i.val r z (by omega) hz
    rw [hW.2 _ (by omega)]
    constructor
    · rintro (h|⟨j,hj,a,ha,z',hz',haddr,hz1,k,hk,hk'⟩)
      · omega
      · obtain ⟨hij,hzj⟩ := rect_unique d i.val j z z' hd hz hz' haddr
        subst j; subst z'
        have ha' := (hP i a ha).mp hz1
        change (P.row i).val%d=z
        rw [ha',hk',Nat.mul_comm k d,Nat.mul_add_mod,Nat.mod_eq_of_lt hz]
    · intro h
      let a := (P.row i).val
      have ha : a<m := (P.row i).isLt
      have he : a%d=z := h
      have hq : a/d≤m := Nat.le_trans (Nat.div_le_self _ _) (by omega)
      have hmul := Nat.mod_add_div a d
      have hh : a=a/d*d+z := by rw [he] at hmul; rw [Nat.mul_comm]; omega
      exact Or.inr ⟨i.val,by omega,a,ha,z,hz,rfl,(hP i a ha).mpr rfl,a/d,hq,hh⟩
  let A := (r+1)*d
  have hmkr : bitAt W A := (hW.2 A (by omega)).mpr (Or.inl rfl)
  have hbnd := hW.1
  have hWlen : W.length=A+1 := by
    have hlt : A<W.length := by
      by_cases hn : A<W.length
      · exact hn
      · have he' : W.getD A false=false := by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
          rfl
        exact False.elim (Bool.false_ne_true (he'.symm.trans hmkr))
    dsimp [A] at hlt ⊢
    omega
  refine ⟨hWlen,hmkr,?_,?_,?_⟩
  · have H := (hrow ⟨0,by omega⟩ 0 hd).mpr R.init
    simpa using H
  · intro i hi
    let j : Fin (r+1) := ⟨i,by omega⟩
    exact ⟨(R.row j).val,(R.row j).isLt,fun z hz=>hrow j z hz⟩
  · intro i hi a ha b hb h1 h2
    let j : Fin r := ⟨i,hi⟩
    have hA := (hrow j.castSucc a ha).mp h1
    have hB := (hrow j.succ b hb).mp h2
    have hu := R.update j
    simpa [hA,hB,inputBits] using hu

def projMatrix (m d : Nat) : Formula :=
  .implies (.and (modAt m 0 1) (projSpec m d)) (modAt d 0 2)

theorem proj_standard (m d : Nat) (hm : 0<m) (hd : 0<d) (hdvd : d∣m) :
    ∀ n : NEnv listModel,∀ s : SEnv listModel,Eval listModel n s (projMatrix m d) := by
  intro n s
  simp only [projMatrix,Eval]
  rintro ⟨hZ,hW⟩
  apply (modAt_eval _ _ _ hd n s).mpr
  exact projLocal_correct m d (n 0) hd hdvd (s 0) (s 1) (s 2)
    ((modAt_eval _ _ _ hm n s).mp hZ) ((projSpec_eval _ _ n s).mp hW)

theorem proj_build (M : Model) (H : Satisfies M V0.Axiom) (m d : Nat)
    (n : NEnv M) (X Z : M.Str) :
    ∃ W,Eval M n (env5 X Z W X X) (projSpec m d) := by
  let s := env5 X Z X X X
  let b := M.add (M.mul (M.add (n 0) M.one) (numValue M d)) M.one
  obtain ⟨W,hw,he⟩ := comprehension_of_satisfies M H
    ((projBit m d (free 0) (free 1)) 0) n s b
  refine ⟨W,?_⟩
  simp only [projSpec,projBit,addr,env5,s,Eval,evalTerm,push,all,existsN,free,len,eq,le,lt,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,add,mul,one,succ,numeral] at he ⊢
  simp [evalNatTerm_generic,b] at he ⊢
  refine ⟨hw,?_⟩
  intro j hle hlt
  exact ⟨(he j hle hlt).mp,(he j hle hlt).mpr⟩

theorem projection_models (M : Model) (m d : Nat) (hm : 0<m) (hd : 0<d) (hdvd : d∣m)
    (HV : Satisfies M V0.Axiom) (HT : TrueBounded M)
    (H1 : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (modal m)) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (modal d) := by
  intro n s
  let X := s 0
  obtain ⟨Z,hZ⟩ := modality_get M m H1 n X
  obtain ⟨W,hW⟩ := proj_build M HV m d n X Z
  have h := HT (projMatrix m d) (proj_standard m d hm hd hdvd) n (env5 X Z W X X)
  have hZ' : Eval M n (env5 X Z W X X) (modAt m 0 1) :=
    (modAt_general M m 0 1 n _).mpr hZ
  change _→Eval M n (env5 X Z W X X) (modAt d 0 2) at h
  have hR := h ⟨hZ',hW⟩
  refine ⟨W,?_⟩
  exact (modAt_general M d 1 0 n (push W s)).mpr
    ((modAt_general M d 0 2 n (env5 X Z W X X)).mp hR)

/-- A family of guard conditions on the numerical parameters, held fixed
    through all witness constructions. The premise requires each input at
    that same environment, and never invokes a larger-scale grant. -/
def GuardedMod (M : Model) (G : NEnv M→Prop) (m : Nat) : Prop :=
  ∀ n : NEnv M, G n → ∀ s : SEnv M,Holds M n s (modal m)

theorem compose_guarded (M : Model) (G : NEnv M→Prop) (m p : Nat) (hm : 0<m) (hp : 0<p)
    (HV : Satisfies M V0.Axiom) (HT : TrueBounded M)
    (H1 : GuardedMod M G m) (H2 : GuardedMod M G p) :
    GuardedMod M G (m*p) := by
  intro n hn s
  let X := s 0
  obtain ⟨Z,hZ⟩ := H1 n hn (fun _=>X)
  have hZ' := (modAt_general M m 1 0 n (push Z (fun _=>X))).mp hZ
  obtain ⟨C,hC⟩ := carry_build M HV m n X Z
  obtain ⟨V,hV⟩ := H2 n hn (fun _=>C)
  have hV' := (modAt_general M p 1 0 n (push V (fun _=>C))).mp hV
  obtain ⟨W,hW⟩ := combine_build M HV m p n X Z C V
  have h := HT (compositionMatrix m p) (composition_standard m p hm hp) n (env5 X Z C V W)
  have eZ : Eval M n (env5 X Z C V W) (modAt m 0 1) :=
    (modAt_general M m 0 1 n _).mpr hZ'
  have eV : Eval M n (env5 X Z C V W) (modAt p 2 3) :=
    (modAt_general M p 2 3 n _).mpr hV'
  change _ → Eval M n (env5 X Z C V W) (modAt (m*p) 0 4) at h
  have hR := h ⟨eZ,hC V W,eV,hW⟩
  refine ⟨W,?_⟩
  exact (modAt_general M (m*p) 1 0 n (push W s)).mpr
    ((modAt_general M (m*p) 0 4 n (env5 X Z C V W)).mp hR)

theorem projection_guarded (M : Model) (G : NEnv M→Prop) (m d : Nat) (hm : 0<m) (hd : 0<d) (hdvd : d∣m)
    (HV : Satisfies M V0.Axiom) (HT : TrueBounded M)
    (H1 : GuardedMod M G m) : GuardedMod M G d := by
  intro n hn s
  let X := s 0
  obtain ⟨Z,hZ⟩ := H1 n hn (fun _=>X)
  have hZ' := (modAt_general M m 1 0 n (push Z (fun _=>X))).mp hZ
  obtain ⟨W,hW⟩ := proj_build M HV m d n X Z
  have h := HT (projMatrix m d) (proj_standard m d hm hd hdvd) n (env5 X Z W X X)
  have eZ : Eval M n (env5 X Z W X X) (modAt m 0 1) :=
    (modAt_general M m 0 1 n _).mpr hZ'
  change _→Eval M n (env5 X Z W X X) (modAt d 0 2) at h
  have hR := h ⟨eZ,hW⟩
  refine ⟨W,?_⟩
  exact (modAt_general M d 1 0 n (push W s)).mpr
    ((modAt_general M d 0 2 n (env5 X Z W X X)).mp hR)

theorem product_guarded_iff (M : Model) (G : NEnv M→Prop) (m p : Nat) (hm : 0<m) (hp : 0<p)
    (HV : Satisfies M V0.Axiom) (HT : TrueBounded M) :
    GuardedMod M G (m*p) ↔ GuardedMod M G m ∧ GuardedMod M G p := by
  constructor
  · intro h
    exact ⟨projection_guarded M G _ _ (Nat.mul_pos hm hp) hm (Nat.dvd_mul_right m p) HV HT h,
      projection_guarded M G _ _ (Nat.mul_pos hm hp) hp (Nat.dvd_mul_left p m) HV HT h⟩
  · rintro ⟨h1,h2⟩
    exact compose_guarded M G m p hm hp HV HT h1 h2

theorem primePower_guarded_iff (M : Model) (G : NEnv M→Prop) (p e : Nat) (hp : 0<p)
    (HV : Satisfies M V0.Axiom) (HT : TrueBounded M) :
    GuardedMod M G (p^(e+1)) ↔ GuardedMod M G p := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ p (e+1),product_guarded_iff M G _ _ (Nat.pow_pos hp) hp HV HT,ih]
    simp

def BoundedTrueAxiom (p : FullFormula) : Prop :=
  ∃ b : Formula, (∀ n : NEnv listModel,∀ s : SEnv listModel,Eval listModel n s b) ∧ p=.bounded b

def BaseAxiom (p : FullFormula) : Prop := V0.Axiom p ∨ BoundedTrueAxiom p

theorem bounded_true_satisfies (M : Model) : Satisfies M BoundedTrueAxiom ↔ TrueBounded M := by
  constructor
  · intro H b hb n s
    exact H (.bounded b) ⟨b,hb,rfl⟩ n s
  · intro H p hp n s
    obtain ⟨b,hb,rfl⟩ := hp
    exact H b hb n s

def ProductBase (m p : Nat) (s : FullFormula) : Prop :=
  BaseAxiom s ∨ s=modal m ∨ s=modal p

theorem product_base_entails (M : Model) (m p : Nat) (hm : 0<m) (hp : 0<p)
    (H : Satisfies M (ProductBase m p)) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (modal (m*p)) := by
  apply compose_models M m p hm hp
  · intro q hq
    exact H q (Or.inl (Or.inl hq))
  · apply (bounded_true_satisfies M).mp
    intro q hq
    exact H q (Or.inl (Or.inr hq))
  · exact H _ (Or.inr (Or.inl rfl))
  · exact H _ (Or.inr (Or.inr rfl))

end ATGPaperIIIModEntail
#print axioms ATGPaperIIIModEntail.scoped_mod
#print axioms ATGPaperIIIModEntail.modAt_eval
#print axioms ATGPaperIIIModEntail.carrySpec_eval
#print axioms ATGPaperIIIModEntail.carryLocal_eq
#print axioms ATGPaperIIIModEntail.combineSpec_eval
#print axioms ATGPaperIIIModEntail.rect_bound
#print axioms ATGPaperIIIModEntail.rect_unique
#print axioms ATGPaperIIIModEntail.prefix_cast_rows
#print axioms ATGPaperIIIModEntail.combineLocal_correct
#print axioms ATGPaperIIIModEntail.composition_standard
#print axioms ATGPaperIIIModEntail.comprehension_of_satisfies
#print axioms ATGPaperIIIModEntail.evalNatTerm_generic
#print axioms ATGPaperIIIModEntail.carry_build
#print axioms ATGPaperIIIModEntail.combine_build
#print axioms ATGPaperIIIModEntail.modAt_general
#print axioms ATGPaperIIIModEntail.modality_get
#print axioms ATGPaperIIIModEntail.compose_models
#print axioms ATGPaperIIIModEntail.power_models
#print axioms ATGPaperIIIModEntail.projSpec_eval
#print axioms ATGPaperIIIModEntail.projLocal_correct
#print axioms ATGPaperIIIModEntail.proj_standard
#print axioms ATGPaperIIIModEntail.proj_build
#print axioms ATGPaperIIIModEntail.projection_models
#print axioms ATGPaperIIIModEntail.compose_guarded
#print axioms ATGPaperIIIModEntail.projection_guarded
#print axioms ATGPaperIIIModEntail.product_guarded_iff
#print axioms ATGPaperIIIModEntail.primePower_guarded_iff
#print axioms ATGPaperIIIModEntail.bounded_true_satisfies
#print axioms ATGPaperIIIModEntail.product_base_entails
