import PaperIPumpingRuleRows1074

namespace ATG.PaperIPumpingFields1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIPumpingPrefix1074 ATG.PaperIPumpingRuleRows1074 ATG.PaperIPumpingModelParse1073
open ATG.GuardedResourcePrograms ATGPaperIIICNBarePow ATGPaperIIIPureBitLength ATGPaperIIICNExponent

def twoM (M : Model) := M.add M.one M.one
def threeM (M : Model) := M.add (twoM M) M.one
def strideM (M : Model) (w : M.Num) := M.add (M.mul (threeM M) w) (twoM M)
def startM (M : Model) (q w r : M.Num) := M.add (M.add q (twoM M)) (M.mul r (strideM M w))
def offsetM (M : Model) (q w r f : M.Num) := M.add (suc M (startM M q w r)) (M.mul f w)
def endM (M : Model) (q w r : M.Num) := offsetM M q w r (threeM M)

def strideE (w : E) : E := add (mul (lit 3) w) (lit 2)
def startE (q w r : E) : E := add (add q (lit 2)) (mul r (strideE w))
def offsetE (q w r f : E) : E := add (add (startE q w r) (lit 1)) (mul f w)

def fieldValue (M : Model) (f a b v : M.Num) : Prop :=
  (f=M.zero∧v=a)∨(f=M.one∧v=b)∨(f=twoM M∧v=b)

def fieldAtE (f a b v : E) : P :=
  or (conj [eq f (lit 0),eq v a]) (or (conj [eq f (lit 1),eq v b]) (conj [eq f (lit 2),eq v b]))

theorem two_eq (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) :
    nv M 2=twoM M := by rw [nv_two (basic_facts M HV s) HV s]; rfl

theorem three_eq (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) :
    nv M 3=threeM M := by rw [show nv M 3=suc M (nv M 2) from rfl,two_eq M HV s]; rfl

variable {M : Model} (A : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include A HV ss

theorem offset_inside (q w r f t : M.Num) (hf : M.le f (twoM M)) (ht : M.le t w) :
    M.le (M.add (M.mul f w) t) (M.mul (threeM M) w) := by
  have h := add_mono2 A HV ss _ _ _ _ (mul_mono A HV ss f (twoM M) w hf) ht
  have he : M.add (M.mul (twoM M) w) w=M.mul (threeM M) w := by change M.add (M.mul (twoM M) w) w=M.mul (suc M (twoM M)) w; rw [suc_mul A HV ss]
  exact he ▸ h

theorem slot_inside (w f t : M.Num) (hf : M.le f (twoM M)) (ht : M.le t w) :
    strict M (M.add M.one (M.add (M.mul f w) t)) (strideM M w) := by
  have h := offset_inside A HV ss M.zero w M.zero f t hf ht
  have h' := add_le_add_left A HV ss _ _ M.one h
  have hi : strict M (M.add M.one (M.mul (threeM M) w)) (strideM M w) := by
    unfold strideM twoM
    have h1 := add_strict_left A HV ss M.one (M.add M.one M.one) (M.mul (threeM M) w)
      ((A.B11 _ _).mp (le_refl A _))
    rw [add_comm A HV ss (M.mul (threeM M) w) M.one] at h1
    exact h1
  exact le_strict_trans A HV ss _ _ _ h' hi

theorem offset_unique (q w r f r' f' : M.Num) (hw : strict M M.zero w)
    (hf : M.le f (twoM M)) (hf' : M.le f' (twoM M))
    (h : offsetM M q w r f=offsetM M q w r' f') : r=r'∧f=f' := by
  unfold offsetM startM suc at h
  have he (r f : M.Num) :
      M.add (M.add (M.add (M.add q (twoM M)) (M.mul r (strideM M w))) M.one) (M.mul f w)=
        M.add (M.add q (twoM M)) (M.add (M.mul r (strideM M w)) (M.add M.one (M.mul f w))) := by
    simp only [add_assoc A HV ss]
  rw [he,he] at h
  have hh:=add_cancel_left A HV ss _ _ _ h
  have h1 := slot_inside A HV ss w f M.zero hf (A.B9 _)
  have h2 := slot_inside A HV ss w f' M.zero hf' (A.B9 _)
  rw [A.B3] at h1 h2
  obtain ⟨hr,heq⟩ := rect_unique_general A HV ss r r' _ _ (strideM M w) h1 h2 hh
  have heq' := add_cancel_left A HV ss _ _ _ heq
  exact ⟨hr,mul_cancel_pos A HV ss _ _ w hw heq'⟩

def selector : Formula :=
  let h:=free 0; let J:=free 1; let q:=free 2; let w:=free 3; let z:=free 4
  let m:=add (add J J) (lit 1)
  (ex m fun r=>ex q fun a=>ex q fun b=>ex (lit 1) fun g=>
    ex (lit 2) fun f=>ex q fun v=>ex w fun t=>ex q fun x=>
      conj [lt r m,dataAt J r a b g,fieldAtE f a b v,
        eq h (idxE (offsetE q w r f) t x),prefAt w z v t x]) 0

theorem selector_eval (ns : NEnv M) :
    Eval M ns ss selector ↔
      ∃ r,M.le r (rows M (ns 1)) ∧ ∃ a,M.le a (ns 2) ∧ ∃ b,M.le b (ns 2) ∧
      ∃ g,M.le g M.one ∧ ∃ f,M.le f (twoM M) ∧ ∃ v,M.le v (ns 2) ∧
      ∃ t,M.le t (ns 3) ∧ ∃ x,M.le x (ns 2) ∧
      strict M r (rows M (ns 1)) ∧ Data M (ns 1) r a b g ∧ fieldValue M f a b v ∧
      ns 0=idxM M (offsetM M (ns 2) (ns 3) r f) t x ∧
      Pref M ss (ns 3) (ns 4) v t x := by
  simp only [selector,dataAt,fieldAtE,prefAt,conj,ex,lt,le,eq,add,mul,free,lit,
    GrammarParseFormula.and,GrammarParseFormula.or,neg,idxE,pair,startE,offsetE,strideE,
    Eval,graphAt_eval,pairT_model,numVal_eq,evalTerm,push,Nat.zero_add,
    nv_one A HV ss,two_eq M HV ss,three_eq M HV ss,show nv M 0=M.zero from rfl,
    rows,suc,strict,V0.lt,Data,fieldValue,idxM,offsetM,startM,strideM,Pref,ATGPaperIIICNBare.QRM,and_true]

theorem field_create (J q w z : M.Num) (hJ : M.le M.one J) (hq : q=suc M J)
    (hw : strict M M.zero w) :
    ∃ D : M.Str,∀ r a b g f v t x,
      strict M r (rows M J)→Data M J r a b g→M.le f (twoM M)→fieldValue M f a b v→
      M.le t w→M.le x q→
      (M.bit (idxM M (offsetM M q w r f) t x) D ↔ Pref M ss w z v t x) := by
  let m:=rows M J
  let oMax:=offsetM M q w m (twoM M)
  let bound:=suc M (idxM M oMax w q)
  let ns : NEnv M:=fun i=>if i=0 then J else if i=1 then q else if i=2 then w else z
  obtain ⟨D,hD,h⟩ := comprehension_of_satisfies M HV selector ns ss bound
  refine ⟨D,?_⟩
  intro r a b g f v t x hr Hd hf Hf ht hx
  have ho : M.le (offsetM M q w r f) oMax := by
    unfold oMax offsetM startM
    apply add_mono2 A HV ss
    · apply suc_le_suc A
      exact add_le_add_left A HV ss _ _ _ (mul_mono A HV ss _ _ _ hr.1)
    · exact mul_mono A HV ss _ _ _ hf
  have hh : strict M (idxM M (offsetM M q w r f) t x) bound :=
    (A.B11 _ _).mp (pairM_mono A HV ss _ _ _ _ (pairM_mono A HV ss _ _ _ _ ho ht) hx)
  have hdata := data_bounds A HV ss J r a b g hJ Hd
  have haJ := hdata.1
  have hbJ := hdata.2.1
  have hJq : M.le J q := hq.symm ▸ le_suc A _ _ (le_refl A _)
  have hV : M.le v q := by
    rcases Hf with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact le_trans A HV ss _ _ _ haJ hJq
    · exact le_trans A HV ss _ _ _ hbJ hJq
    · exact le_trans A HV ss _ _ _ hbJ hJq
  rw [h _ hh,selector_eval A HV ss]
  change (∃ r',M.le r' m ∧ ∃ a',M.le a' q ∧ ∃ b',M.le b' q ∧
    ∃ g',M.le g' M.one ∧ ∃ f',M.le f' (twoM M) ∧ ∃ v',M.le v' q ∧
    ∃ t',M.le t' w ∧ ∃ x',M.le x' q ∧
    strict M r' m ∧ Data M J r' a' b' g' ∧ fieldValue M f' a' b' v' ∧
    idxM M (offsetM M q w r f) t x=idxM M (offsetM M q w r' f') t' x' ∧
    Pref M ss w z v' t' x') ↔ _
  constructor
  · rintro ⟨r',hr',a',ha',b',hb',g',hg',f',hf',v',hv',t',ht',x',hx',hR',HD',HF',he,hP⟩
    obtain ⟨he1,rfl⟩ := pairM_injective A HV ss _ _ _ _ he
    obtain ⟨he2,rfl⟩ := pairM_injective A HV ss _ _ _ _ he1
    obtain ⟨rfl,rfl⟩ := offset_unique A HV ss q w r f r' f' hw hf hf' he2
    obtain ⟨rfl,rfl,rfl⟩ := data_unique A HV ss J r a b g a' b' g' hJ Hd HD'
    have hne0 := (one_positive A HV ss).2
    have hne1 : M.one≠twoM M := ((A.B11 _ _).mp (le_refl A _)).2
    have hne2 : M.zero≠twoM M := by rw [←two_eq M HV ss]; exact (nv_strict A 0 2 (by decide)).2
    rcases Hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases HF' with ⟨hF,rfl⟩|⟨hF,rfl⟩|⟨hF,rfl⟩ <;> try exact hP
    all_goals first | exact False.elim (hne0 hF) | exact False.elim (hne0 hF.symm) |
        exact False.elim (hne1 hF) | exact False.elim (hne1 hF.symm) |
        exact False.elim (hne2 hF) | exact False.elim (hne2 hF.symm)
  · intro hp
    exact ⟨r,hr.1,a,le_trans A HV ss _ _ _ haJ hJq,b,le_trans A HV ss _ _ _ hbJ hJq,
      g,(hdata.2.2.elim (fun he=>he.symm ▸ A.B9 _) (fun he=>he.symm ▸ le_refl A _)),
      f,hf,v,hV,t,ht,x,hx,hr,Hd,Hf,rfl,hp⟩

#print axioms two_eq
#print axioms three_eq
#print axioms offset_inside
#print axioms slot_inside
#print axioms offset_unique
#print axioms selector_eval
#print axioms field_create
end ATG.PaperIPumpingFields1074
