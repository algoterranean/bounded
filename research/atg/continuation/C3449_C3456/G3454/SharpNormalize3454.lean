import LengthModel3446
namespace G3446
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarBits
open ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open ATG.TwoSorted ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def numTerm {n:Nat}(a b:Map n):NTerm→Term n
 | .var i=>a i
 | .zero=>z
 | .one=>one
 | .add t u=>add (numTerm a b t) (numTerm a b u)
 | .mul t u=>mul (numTerm a b t) (numTerm a b u)
 | .length i=>len (b i)

/-- Exact genuinely Sharp BForm: old numeric binders are now ordinary
numeric variables guarded both by the old bound and by |carrier|. -/
def normalize : {n:Nat}→Map n→Map n→Term n→Formula→BForm n
 | _,_,_,_,.falsum=>.openF .falsum
 | _,_,_,_,.truth=>.not (.openF .falsum)
 | _,a,b,_,.eq t u=>.openF (.eq (numTerm a b t) (numTerm a b u))
 | _,a,b,_,.strEq i j=>.openF (.eq (b i) (b j))
 | _,a,b,_,.le t u=>.openF (.le (numTerm a b t) (numTerm a b u))
 | _,a,b,_,.bit t j=>.openF (.eq (bitTerm (b j) (numTerm a b t)) one)
 | _,a,b,c,.not p=>.not (normalize a b c p)
 | _,a,b,c,.and p q=>.and (normalize a b c p) (normalize a b c q)
 | _,a,b,c,.or p q=>.or (normalize a b c p) (normalize a b c q)
 | _,a,b,c,.implies p q=>.imp (normalize a b c p) (normalize a b c q)
 | _,a,b,c,.allLE t p=>.allLE (len c)
    (.imp (.openF (.le (.var 0) (weaken (numTerm a b t)))) (normalize (bindMap a) (liftMap b) (weaken c) p))
 | _,a,b,c,.someLE t p=>.someLE (len c)
    (.and (.openF (.le (.var 0) (weaken (numTerm a b t)))) (normalize (bindMap a) (liftMap b) (weaken c) p))

theorem normalize_sharp (p:Formula) : ∀ {n:Nat}(a b:Map n)(c:Term n),Sharp (normalize a b c p):=by
  induction p with
  | falsum | eq | strEq | le | bit => intros; exact Sharp.openF _
  | truth=> intros; exact .not (.openF _)
  | not p hp=>intros;exact .not (hp _ _ _)
  | and p q hp hq=>intros;exact .and (hp _ _ _) (hq _ _ _)
  | or p q hp hq=>intros;exact .or (hp _ _ _) (hq _ _ _)
  | implies p q hp hq=>intros;exact .imp (hp _ _ _) (hq _ _ _)
  | allLE t p hp=>intros;exact .allLen _ (.imp (.openF _) (hp _ _ _))
  | someLE t p hp=>intros;exact .someLen _ (.and (.openF _) (hp _ _ _))

def Within (M:Model)(K:M.Num)(v:NEnv M)(s:SEnv M):Formula→Prop
 | .not p=>Within M K v s p
 | .and p q|.or p q|.implies p q=>Within M K v s p ∧ Within M K v s q
 | .allLE t p|.someLE t p=>M.le (ATG.TwoSorted.evalTerm M v s t) K ∧
    ∀u,M.le u (ATG.TwoSorted.evalTerm M v s t)→Within M K (push u v) s p
 | _=>True

variable {P:Structure}{M:Model}(B:Bridge P M)
theorem numTerm_exact {n:Nat}(x:Env P n)(a b:Map n)(v:NEnv M)
    (ha:∀i,value P (a i) x=B.mag (v i))(t:NTerm):
    value P (numTerm a b t) x=B.mag (ATG.TwoSorted.evalTerm M v (sEnv B x b) t):=by
  induction t with
  | var i=>exact ha i
  | zero=>exact term_exact B x a b .zero
  | one=>exact term_exact B x a b .one
  | length i=>exact term_exact B x a b (.length i)
  | add t u ht hu=>
    change P.func .add (fun j=>value P (![numTerm a b t,numTerm a b u] j) x)=_
    have he:(fun j=>value P (![numTerm a b t,numTerm a b u] j) x)=
      ![value P (numTerm a b t) x,value P (numTerm a b u) x]:=by funext j;cases j using Fin.cases <;> first | rfl | (rename_i k;rw [Fin.eq_zero k];rfl)
    rw [he,ht,hu];exact B.add_eq _ _
  | mul t u ht hu=>
    change P.func .mul (fun j=>value P (![numTerm a b t,numTerm a b u] j) x)=_
    have he:(fun j=>value P (![numTerm a b t,numTerm a b u] j) x)=
      ![value P (numTerm a b t) x,value P (numTerm a b u) x]:=by funext j;cases j using Fin.cases <;> first | rfl | (rename_i k;rw [Fin.eq_zero k];rfl)
    rw [he,ht,hu];exact B.mul_eq _ _

theorem boundBind {n:Nat}(a:Map n)(x:Env P n)(v:NEnv M)
    (ha:∀i,value P (a i) x=B.mag (v i))(u:M.Num):
    ∀i,value P (bindMap a i) (extend (B.mag u) x)=B.mag (push u v i):=by
  intro i;cases i with
  | zero=>rfl
  | succ i=>exact (value_weaken P (a i) x (B.mag u)).trans (ha i)

theorem normalize_exact (down:∀a b,P.le a (B.mag b)→∃u,B.mag u=a)
    (trans:∀a b c,M.le a b→M.le b c→M.le a c)
    (p:Formula) : ∀ {n:Nat}(x:Env P n)(a b:Map n)(c:Term n)(v:NEnv M)
      (ha:∀i,value P (a i) x=B.mag (v i)),
      Within M (B.num (value P c x)) v (sEnv B x b) p →
      (ATG.BinaryPVFOL.Holds P x (bEmbed (normalize a b c p))↔Eval M v (sEnv B x b) p):=by
  induction p with
  | falsum=>intros;rfl
  | truth=>intros;simp [normalize,bEmbed,embedOpen,ATG.BinaryPVFOL.Holds,Eval]
  | eq t u=>intros;simp only [normalize,bEmbed,embedOpen,ATG.BinaryPVFOL.Holds,Eval,numTerm_exact B _ _ _ _ ‹_›,B.mag_inj.eq_iff]
  | strEq i j=>intros;simp only [normalize,bEmbed,embedOpen,ATG.BinaryPVFOL.Holds,Eval,sEnv,B.str_inj.eq_iff]
  | le t u=>intros;simp only [normalize,bEmbed,embedOpen,ATG.BinaryPVFOL.Holds,Eval,numTerm_exact B _ _ _ _ ‹_›,B.le_eq]
  | bit t j=>
    intro n x a b c v ha _
    change P.func bitCode (fun k=>value P (![b j,numTerm a b t] k) x)=value P one x ↔ _
    have he:(fun k=>value P (![b j,numTerm a b t] k) x)=
      ![value P (b j) x,value P (numTerm a b t) x]:=by funext k;cases k using Fin.cases <;> first | rfl | (rename_i l;rw [Fin.eq_zero l];rfl)
    rw [he,numTerm_exact B x a b v ha,show value P one x=B.mag M.one from term_exact B x a b .one]
    exact B.bit_eq _ _
  | not p hp=>intro n x a b c v ha h;exact not_congr (hp x a b c v ha h)
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intro n x a b c v ha h
    simp only [normalize,bEmbed,ATG.BinaryPVFOL.Holds,Eval,hp x a b c v ha h.1,hq x a b c v ha h.2]
  | allLE t p hp=>
    intro n x a b c v ha hw
    obtain ⟨hc,hpwithin⟩:=hw
    rw [normalize,all_sem]
    change (∀y,P.le y (value P (len c) x)→
      (P.le y (value P (weaken (numTerm a b t)) (extend y x))→
        ATG.BinaryPVFOL.Holds P (extend y x) (bEmbed (normalize (bindMap a) (liftMap b) (weaken c) p))))↔_
    rw [show value P (len c) x=B.mag (B.num (value P c x)) from B.len_num _]
    simp only [value_weaken,numTerm_exact B x a b v ha]
    constructor
    · intro hh u hu
      have hC:=trans _ _ _ hu hc
      have hE:=hh (B.mag u) ((B.le_eq _ _).mpr hC) ((B.le_eq _ _).mpr hu)
      have hw' : Within M (B.num (value P (weaken c) (extend (B.mag u) x))) (push u v) (sEnv B (extend (B.mag u) x) (liftMap b)) p := by
        simpa only [value_weaken,s_lift] using hpwithin u hu
      have he' := (hp _ _ _ _ _ (boundBind B a x v ha u) hw').mp hE
      simpa only [s_lift B x b] using he'
    · intro hh y hy hyt
      obtain ⟨u,rfl⟩:=down y _ hy
      have hu: M.le u _ := (B.le_eq _ _).mp hyt
      apply (hp _ _ _ _ _ (boundBind B a x v ha u) ?_).mpr
      · simpa only [s_lift B x b] using hh u hu
      · simpa only [value_weaken,s_lift] using hpwithin u hu
  | someLE t p hp=>
    intro n x a b c v ha hw
    obtain ⟨hc,hpwithin⟩:=hw
    rw [normalize,some_sem]
    change (∃y,P.le y (value P (len c) x)∧
      (P.le y (value P (weaken (numTerm a b t)) (extend y x))∧
        ATG.BinaryPVFOL.Holds P (extend y x) (bEmbed (normalize (bindMap a) (liftMap b) (weaken c) p))))↔_
    rw [show value P (len c) x=B.mag (B.num (value P c x)) from B.len_num _]
    simp only [value_weaken,numTerm_exact B x a b v ha]
    constructor
    · rintro ⟨y,hy,hyt,hE⟩
      obtain ⟨u,rfl⟩:=down y _ hy
      have hu: M.le u _ := (B.le_eq _ _).mp hyt
      refine ⟨u,hu,?_⟩
      have hw' : Within M (B.num (value P (weaken c) (extend (B.mag u) x))) (push u v) (sEnv B (extend (B.mag u) x) (liftMap b)) p := by
        simpa only [value_weaken,s_lift] using hpwithin u hu
      have he' := (hp _ _ _ _ _ (boundBind B a x v ha u) hw').mp hE
      simpa only [s_lift B x b] using he'
    · rintro ⟨u,hu,hE⟩
      have hC:=trans _ _ _ hu hc
      refine ⟨B.mag u,(B.le_eq _ _).mpr hC,(B.le_eq _ _).mpr hu,?_⟩
      apply (hp _ _ _ _ _ (boundBind B a x v ha u) ?_).mpr
      · simpa only [s_lift B x b] using hE
      · simpa only [value_weaken,s_lift] using hpwithin u hu

#print axioms normalize_sharp
#print axioms numTerm_exact
#print axioms boundBind
#print axioms normalize_exact
end
end G3446
