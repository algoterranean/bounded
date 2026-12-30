import WireNat2601
namespace ATG.PAResearch.R2601
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P

def SignRel (w p s:A.α):Prop :=
  ((M).bit p w∧s=oneA A)∨(¬(M).bit p w∧s=A.zero)

def LitField (w b u n s r:A.α):Prop :=
  ∃p,NatField A P w b u n p ∧ n≠A.zero ∧ r=A.succ p ∧ leP A r b ∧ SignRel A P w p s

theorem sign_total (w p:A.α):∃s,SignRel A P w p s:=by
  classical
  by_cases h:(M).bit p w
  · exact ⟨oneA A,Or.inl ⟨h,rfl⟩⟩
  · exact ⟨A.zero,Or.inr ⟨h,rfl⟩⟩

theorem sign_unique (w p s t:A.α)(h:SignRel A P w p s)(h':SignRel A P w p t):s=t:=by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases h' with ⟨h',rfl⟩|⟨h',rfl⟩
  · rfl
  · exact False.elim (h' h)
  · exact False.elim (h h')
  · rfl

theorem literal_field_unique (w b u n n' s s' r r':A.α)
    (h:LitField A P w b u n s r)(h':LitField A P w b u n' s' r'):
    n=n'∧s=s'∧r=r':=by
  obtain ⟨p,hp,hn,hr,hb,hs⟩:=h
  obtain ⟨q,hq,hn',hr',hb',hs'⟩:=h'
  obtain ⟨hN,hP⟩:=nat_field_unique A P w b u n n' p q hp hq
  subst q
  exact ⟨hN,sign_unique A P w p s s' hs hs',hr.trans hr'.symm⟩

theorem literal_field_on_nat (w b u n p:A.α)(h:NatField A P w b u n p)(hn:n≠A.zero)
    (hb:leP A (A.succ p) b):∃s,LitField A P w b u n s (A.succ p):=by
  obtain ⟨s,hs⟩:=sign_total A P w p
  exact ⟨s,p,h,hn,rfl,hb,hs⟩

-- Free w0,b1,u2,n3,s4,r5; bind p=cursor just after readNat.
def litNatMap : TS
  | 0=>.var 1 | 1=>.var 2 | 2=>.var 3 | 3=>.var 4 | _=>.var 0

def litFieldD : DFormula :=
  .ex (dand (substF litNatMap natFieldD)
    (dand (.neg (.eq (.var 4) .zero))
      (dand (.eq (.var 6) (.succ (.var 0)))
        (dand (dle (.var 6) (.var 2))
          (dor (dand (bitD (.var 1) (.var 0)) (.eq (.var 5) (.succ .zero)))
            (dand (.neg (bitD (.var 1) (.var 0))) (.eq (.var 5) .zero)))))))

def litEnv (w b u n s r:A.α):A.Env
  | 0=>w | 1=>b | 2=>u | 3=>n | 4=>s | _=>r

theorem litFieldD_eval (w b u n s r:A.α):
    feval E (litEnv A w b u n s r) litFieldD↔LitField A P w b u n s r:=by
  unfold litFieldD LitField SignRel
  change (∃p,feval E (push p (litEnv A w b u n s r)) (dand _ _))↔_
  have hm(p:A.α):Arithmetic.envT E (push p (litEnv A w b u n s r)) litNatMap =
      natEnv A w b u n p:=by
    funext j;rcases j with _|_|_|_|j <;> rfl
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,hm,natFieldD_eval A P,Arithmetic.dle_eval E H,Arithmetic.dor_eval]
  have he(p:A.α):feval E (push p (litEnv A w b u n s r)) (.neg (bitD (.var 1) (.var 0)))↔¬(M).bit p w:=by
    change ¬feval E _ (bitD _ _)↔_
    rw [bitD_internal E H Q]
    rfl
  simp only [he,bitD_internal E H Q]
  rfl

#print axioms literal_field_unique
#print axioms literal_field_on_nat
#print axioms litFieldD_eval
end ATG.PAResearch.R2601
