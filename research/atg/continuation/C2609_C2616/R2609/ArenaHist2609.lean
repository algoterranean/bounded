import ArenaWire2609
namespace ATG.PAResearch.R2609
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585 ATG.PAResearch.R2601
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

-- Totalized actual variable-arity row decoder: failure keeps previous
-- cursor and writes zero tuple. Strict progress is exactly successful parse.
def RowStep (w b i u r op l rr v:A.α):Prop :=
  ArenaRow A P w b i u r op l rr v∨
    ((¬∃r op l rr v,ArenaRow A P w b i u r op l rr v)∧
      r=u∧op=A.zero∧l=A.zero∧rr=A.zero∧v=A.zero)

theorem rowStep_total (w b i u:A.α):∃r op l rr v,RowStep A P w b i u r op l rr v:=by
  classical
  by_cases h:∃r op l rr v,ArenaRow A P w b i u r op l rr v
  · obtain ⟨r,op,l,rr,v,h⟩:=h
    exact ⟨r,op,l,rr,v,Or.inl h⟩
  · exact ⟨u,A.zero,A.zero,A.zero,A.zero,Or.inr ⟨h,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem rowStep_success (w b i u r op l rr v:A.α)(h:RowStep A P w b i u r op l rr v):
    ArenaRow A P w b i u r op l rr v↔ltP A u r:=by
  constructor
  · intro h;exact (arenaRow_paid A P _ _ _ _ _ _ _ _ _ h).1
  · intro hs
    rcases h with h|⟨_,rfl,_,_,_,_⟩
    · exact h
    · exact False.elim (lt_irrefl A C0 _ hs)

def rowExistMap : TS
| 0=>.var 5 | 1=>.var 6 | 2=>.var 7 | 3=>.var 8
| 4=>.var 4 | 5=>.var 3 | 6=>.var 2 | 7=>.var 1 | _=>.var 0

def rowStepD : DFormula :=
  dor arenaRowD
    (dand (.neg (.ex (.ex (.ex (.ex (.ex (substF rowExistMap arenaRowD)))))))
      (dand (.eq (.var 4) (.var 3)) (dand (.eq (.var 5) .zero)
        (dand (.eq (.var 6) .zero) (dand (.eq (.var 7) .zero) (.eq (.var 8) .zero))))))

theorem rowStepD_eval (w b i u r op l rr v:A.α):
    feval E (rowEnv A w b i u r op l rr v) rowStepD↔RowStep A P w b i u r op l rr v:=by
  unfold rowStepD RowStep
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,arenaRowD_eval A P]
  have he:feval E (rowEnv A w b i u r op l rr v)
    (.ex (.ex (.ex (.ex (.ex (substF rowExistMap arenaRowD))))))↔
      ∃r op l rr v,ArenaRow A P w b i u r op l rr v:=by
    change (∃r' op' l' rr' v',feval E _ (substF _ _))↔_
    have hm(r' op' l' rr' v':A.α):Arithmetic.envT E
        (push v' (push rr' (push l' (push op' (push r' (rowEnv A w b i u r op l rr v)))))) rowExistMap =
        rowEnv A w b i u r' op' l' rr' v':=by
      funext j;rcases j with _|_|_|_|_|_|_|_|j <;> rfl
    simp only [Arithmetic.substF_eval,hm,arenaRowD_eval A P]
    rfl
  change (_∨(¬feval E _ (.ex _)∧feval E _ (dand _ _)))↔_
  rw [he]
  simp only [Arithmetic.dand_eval]
  rfl

structure RowHistory (A:Arithmetic) where
  ca:A.α
  cc:A.α
  oa:A.α
  oc:A.α
  la:A.α
  lc:A.α
  ra:A.α
  rc:A.α
  va:A.α
  vc:A.α

noncomputable def curs (T:RowHistory A)(i:A.α):A.α:=beta E T.ca T.cc i
noncomputable def ops (T:RowHistory A)(i:A.α):A.α:=beta E T.oa T.oc i
noncomputable def lhs (T:RowHistory A)(i:A.α):A.α:=beta E T.la T.lc i
noncomputable def rhs (T:RowHistory A)(i:A.α):A.α:=beta E T.ra T.rc i
noncomputable def vars (T:RowHistory A)(i:A.α):A.α:=beta E T.va T.vc i

def HistOK (T:RowHistory A)(w b u k:A.α):Prop :=
  curs A P T A.zero=u∧ops A P T A.zero=A.zero∧lhs A P T A.zero=A.zero∧
  rhs A P T A.zero=A.zero∧vars A P T A.zero=A.zero∧
  ∀i,ltP A i k→RowStep A P w b i (curs A P T i)
    (curs A P T (A.succ i)) (ops A P T (A.succ i)) (lhs A P T (A.succ i))
    (rhs A P T (A.succ i)) (vars A P T (A.succ i))

-- k,w,b,u; 10 outer table witnesses then index i, previous cursor p,
-- next cursor r, opcode o, lhs l, rhs rr, variable v:
-- v0,rr1,l2,o3,r4,p5,i6,vc7,va8,rc9,ra10,lc11,la12,oc13,oa14,cc15,ca16,k17,w18,b19,u20.
def historyStepMap : TS
| 0 => .var 18| 1 => .var 19| 2 => .var 6| 3 => .var 5| 4 => .var 4| 5 => .var 3| 6 => .var 2| 7 => .var 1| _ => .var 0

def historyRowD : DFormula :=
  dand (dbeta (.var 16) (.var 15) (.var 6) (.var 5))
    (dand (dbeta (.var 16) (.var 15) (.succ (.var 6)) (.var 4))
      (dand (dbeta (.var 14) (.var 13) (.succ (.var 6)) (.var 3))
        (dand (dbeta (.var 12) (.var 11) (.succ (.var 6)) (.var 2))
          (dand (dbeta (.var 10) (.var 9) (.succ (.var 6)) (.var 1))
            (dand (dbeta (.var 8) (.var 7) (.succ (.var 6)) (.var 0))
              (substF historyStepMap rowStepD))))))

def historyBodyD : DFormula :=
  dand (dbeta (.var 9) (.var 8) .zero (.var 13))
    (dand (dbeta (.var 7) (.var 6) .zero .zero)
      (dand (dbeta (.var 5) (.var 4) .zero .zero)
        (dand (dbeta (.var 3) (.var 2) .zero .zero)
          (dand (dbeta (.var 1) (.var 0) .zero .zero)
            (dallBelow (.var 10) (.ex (.ex (.ex (.ex (.ex (.ex historyRowD)))))))))))

def historyPrefixD : DFormula :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex historyBodyD)))))))))

def histEnv (w b u:A.α):A.Env
| 0=>w| 1 => b| _ => u

def histBodyEnv (w b u k:A.α)(T:RowHistory A):A.Env :=
  push T.vc (push T.va (push T.rc (push T.ra (push T.lc (push T.la (push T.oc (push T.oa
    (push T.cc (push T.ca (push k (histEnv A w b u)))))))))))

theorem historyBody_eval (w b u k:A.α)(T:RowHistory A):
    feval E (histBodyEnv A w b u k T) historyBodyD↔HistOK A P T w b u k:=by
  unfold historyBodyD HistOK
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
  have hr(i p r op l rr v:A.α):Arithmetic.envT E
      (push v (push rr (push l (push op (push r (push p (push i (histBodyEnv A w b u k T)))))))) historyStepMap =
      rowEnv A w b i p r op l rr v:=by
    funext j;rcases j with _|_|_|_|_|_|_|_|j <;> rfl
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,hs⟩
    refine ⟨h0.symm,h1.symm,h2.symm,h3.symm,h4.symm,?_⟩
    intro i hi
    obtain ⟨p,r,op,l,rr,v,hh⟩:=hs i hi
    simp only [historyRowD,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.substF_eval,hr,rowStepD_eval A P] at hh
    obtain ⟨hp,he,hO,hL,hR,hV,hrow⟩:=hh
    change p=curs A P T i at hp
    change r=curs A P T (A.succ i) at he
    change op=ops A P T (A.succ i) at hO
    change l=lhs A P T (A.succ i) at hL
    change rr=rhs A P T (A.succ i) at hR
    change v=vars A P T (A.succ i) at hV
    rwa [hp,he,hO,hL,hR,hV] at hrow
  · rintro ⟨h0,h1,h2,h3,h4,hs⟩
    refine ⟨h0.symm,h1.symm,h2.symm,h3.symm,h4.symm,?_⟩
    intro i hi
    refine ⟨curs A P T i,curs A P T (A.succ i),ops A P T (A.succ i),lhs A P T (A.succ i),
      rhs A P T (A.succ i),vars A P T (A.succ i),?_⟩
    simp only [historyRowD,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.substF_eval,hr,rowStepD_eval A P]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,hs i hi⟩

theorem historyPrefix_eval (w b u k:A.α):
    feval E (push k (histEnv A w b u)) historyPrefixD↔
      ∃T:RowHistory A,HistOK A P T w b u k:=by
  unfold historyPrefixD
  change (∃ca cc oa oc la lc ra rc va vc,feval E _ historyBodyD)↔_
  constructor
  · rintro ⟨ca,cc,oa,oc,la,lc,ra,rc,va,vc,h⟩
    exact ⟨⟨ca,cc,oa,oc,la,lc,ra,rc,va,vc⟩,(historyBody_eval A P w b u k _).mp h⟩
  · rintro ⟨T,h⟩
    exact ⟨T.ca,T.cc,T.oa,T.oc,T.la,T.lc,T.ra,T.rc,T.va,T.vc,
      (historyBody_eval A P w b u k _).mpr h⟩

theorem history_total (w b u k:A.α):∃T:RowHistory A,HistOK A P T w b u k:=by
  let ρ:=histEnv A w b u
  obtain ⟨ca,cc,hc⟩:=(B).singleton u
  obtain ⟨a,c,hz⟩:=(B).singleton A.zero
  have h0:feval E (push A.zero ρ) historyPrefixD:=
    (historyPrefix_eval A P _ _ _ _).mpr
      ⟨⟨ca,cc,a,c,a,c,a,c,a,c⟩,hc,hz,hz,hz,hz,fun i hi=>False.elim (not_lt_zero A C0 _ hi)⟩
  have hs(i:A.α)(hi:feval E (push i ρ) historyPrefixD):feval E (push (A.succ i) ρ) historyPrefixD:=by
    obtain ⟨T,hc,ho,hl,hr,hv,hrows⟩:=(historyPrefix_eval A P _ _ _ _).mp hi
    obtain ⟨r,op,l,rr,v,hstep⟩:=rowStep_total A P w b i (curs A P T i)
    obtain ⟨ca,cc,hCp,hCn⟩:=(B).append T.ca T.cc i r
    obtain ⟨oa,oc,hOp,hOn⟩:=(B).append T.oa T.oc i op
    obtain ⟨la,lc,hLp,hLn⟩:=(B).append T.la T.lc i l
    obtain ⟨ra,rc,hRp,hRn⟩:=(B).append T.ra T.rc i rr
    obtain ⟨va,vc,hVp,hVn⟩:=(B).append T.va T.vc i v
    apply (historyPrefix_eval A P _ _ _ _).mpr
    refine ⟨⟨ca,cc,oa,oc,la,lc,ra,rc,va,vc⟩,(hCp _ (zero_le A C0 _)).trans hc,
      (hOp _ (zero_le A C0 _)).trans ho,(hLp _ (zero_le A C0 _)).trans hl,
      (hRp _ (zero_le A C0 _)).trans hr,(hVp _ (zero_le A C0 _)).trans hv,?_⟩
    intro j hj
    rcases (lt_succ_cases A C0 _ _).mp hj with hj|rfl
    · unfold curs ops lhs rhs vars
      have hle:leP A j i:=lt_le A _ _ hj
      have hsle:leP A (A.succ j) i:=(succ_le_lt A C0 _ _).mpr hj
      rw [hCp _ hle,hCp _ hsle,hOp _ hsle,hLp _ hsle,hRp _ hsle,hVp _ hsle]
      exact hrows j hj
    · unfold curs ops lhs rhs vars
      change beta E ca cc (A.succ j)=r at hCn
      change beta E oa oc (A.succ j)=op at hOn
      change beta E la lc (A.succ j)=l at hLn
      change beta E ra rc (A.succ j)=rr at hRn
      change beta E va vc (A.succ j)=v at hVn
      rw [hCn,hOn,hLn,hRn,hVn,hCp _ (ATG.PAResearch.L2525.le_refl A C0 _)]
      exact hstep
  exact (historyPrefix_eval A P _ _ _ _).mp (I historyPrefixD ρ h0 hs k)

#print axioms rowStepD_eval
#print axioms historyBody_eval
#print axioms historyPrefix_eval
#print axioms history_total
end ATG.PAResearch.R2609
