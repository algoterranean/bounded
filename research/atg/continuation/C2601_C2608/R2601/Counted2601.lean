import WireNat2601
namespace ATG.PAResearch.R2601
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

-- Total deterministic step: on malformed field hold cursor fixed, return zero.
-- Thus failure is sticky under repeated calls and strict advance characterizes success.
def NatStep (w b u x r:A.α):Prop :=
  NatField A P w b u x r ∨
  ((¬∃x r,NatField A P w b u x r)∧x=A.zero∧r=u)

theorem natStep_total (w b u:A.α):∃x r,NatStep A P w b u x r:=by
  classical
  by_cases h:∃x r,NatField A P w b u x r
  · obtain ⟨x,r,h⟩:=h
    exact ⟨x,r,Or.inl h⟩
  · exact ⟨A.zero,u,Or.inr ⟨h,rfl,rfl⟩⟩

theorem natStep_unique (w b u x y r s:A.α)(h:NatStep A P w b u x r)
    (h':NatStep A P w b u y s):x=y∧r=s:=by
  rcases h with h|⟨h,hx,hr⟩ <;> rcases h' with h'|⟨h',hy,hs⟩
  · exact nat_field_unique A P w b u x y r s h h'
  · exact False.elim (h' ⟨x,r,h⟩)
  · exact False.elim (h ⟨y,s,h'⟩)
  · exact ⟨hx.trans hy.symm,hr.trans hs.symm⟩

theorem natStep_success (w b u x r:A.α)(h:NatStep A P w b u x r):
    NatField A P w b u x r↔ltP A u r:=by
  constructor
  · intro hf;exact (field_cursor_advance A P _ _ _ _ _ hf).1
  · intro hf
    rcases h with h|⟨_,_,rfl⟩
    · exact h
    · exact False.elim (lt_irrefl A C0 _ hf)

-- Literal accepted-field-or-failure relation. Free w,b,u,x,r.
def someFieldMap : TS
  | 0=>.var 2 | 1=>.var 3 | 2=>.var 4 | 3=>.var 1 | _=>.var 0

def natStepD : DFormula :=
  dor natFieldD
    (dand (.neg (.ex (.ex (substF someFieldMap natFieldD))))
      (dand (.eq (.var 3) .zero) (.eq (.var 4) (.var 2))))

theorem natStepD_eval (w b u x r:A.α):
    feval E (natEnv A w b u x r) natStepD↔NatStep A P w b u x r:=by
  unfold natStepD NatStep
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,natFieldD_eval A P]
  have h:feval E (natEnv A w b u x r) (.ex (.ex (substF someFieldMap natFieldD)))↔
      ∃y s,NatField A P w b u y s:=by
    change (∃y s,feval E (push s (push y (natEnv A w b u x r))) (substF _ _))↔_
    have hm(y s:A.α):Arithmetic.envT E (push s (push y (natEnv A w b u x r))) someFieldMap=
      natEnv A w b u y s:=by
        funext j;rcases j with _|_|_|_|j <;> rfl
    simp only [Arithmetic.substF_eval,hm,natFieldD_eval A P]
    rfl
  change (_∨(¬feval E _ (.ex (.ex _)) ∧ _∧_))↔_
  rw [h]
  rfl

-- Counted fields: values and cursors in two actual beta-coded histories.
-- Cursor[0]=start, value[0]=0 dummy, value[i+1] is field at cursor[i].
def CountedHist (w b u k ca cc xa xc:A.α):Prop :=
  beta E ca cc A.zero=u ∧ beta E xa xc A.zero=A.zero ∧
  ∀i,ltP A i k→NatStep A P w b (beta E ca cc i)
    (beta E xa xc (A.succ i)) (beta E ca cc (A.succ i))

def countStepMap : TS
  | 0=>.var 9 | 1=>.var 10 | 2=>.var 2 | 3=>.var 0 | _=>.var 1

-- free k0,w1,b2,u3. After bind ca,cc,xa,xc, then i,p,q,x in row.
def countBodyD : DFormula :=
  dand (dand (dbeta (.var 3) (.var 2) .zero (.var 7))
             (dbeta (.var 1) (.var 0) .zero .zero))
    (dallBelow (.var 4) (.ex (.ex (.ex
      (dand
        (dand (dbeta (.var 7) (.var 6) (.var 3) (.var 2))
              (dbeta (.var 7) (.var 6) (.succ (.var 3)) (.var 1)))
        (dand (dbeta (.var 5) (.var 4) (.succ (.var 3)) (.var 0))
          (substF countStepMap natStepD)))))))

def countPrefixD : DFormula := .ex (.ex (.ex (.ex countBodyD)))
def countEnv (w b u:A.α):A.Env
  | 0=>w | 1=>b | _=>u

theorem countBodyD_eval (w b u k ca cc xa xc:A.α):
    feval E (push xc (push xa (push cc (push ca (push k (countEnv A w b u)))))) countBodyD ↔
      CountedHist A P w b u k ca cc xa xc := by
  unfold countBodyD CountedHist
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
    Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
  have hm(i p q x:A.α):Arithmetic.envT E
      (push x (push q (push p (push i (push xc (push xa (push cc (push ca (push k (countEnv A w b u)))))))))) countStepMap =
      natEnv A w b p x q:=by
    funext j;rcases j with _|_|_|_|j <;> rfl
  constructor
  · rintro ⟨⟨h0,h1⟩,hrs⟩
    refine ⟨h0.symm,h1.symm,?_⟩
    intro i hi
    obtain ⟨p,q,x,hh⟩:=hrs i hi
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,
      Arithmetic.substF_eval,hm,natStepD_eval A P] at hh
    obtain ⟨⟨hp,hq⟩,hx,hs⟩:=hh
    change p=beta E ca cc i at hp
    change q=beta E ca cc (A.succ i) at hq
    change x=beta E xa xc (A.succ i) at hx
    rwa [hp,hq,hx] at hs
  · rintro ⟨h0,h1,hs⟩
    refine ⟨⟨h0.symm,h1.symm⟩,?_⟩
    intro i hi
    refine ⟨beta E ca cc i,beta E ca cc (A.succ i),beta E xa xc (A.succ i),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,
      Arithmetic.substF_eval,hm,natStepD_eval A P]
    exact ⟨⟨rfl,rfl⟩,rfl,hs i hi⟩

theorem countPrefix_eval (w b u k:A.α):
    feval E (push k (countEnv A w b u)) countPrefixD ↔
      ∃ca cc xa xc,CountedHist A P w b u k ca cc xa xc := by
  unfold countPrefixD
  change (∃ca cc xa xc,feval E _ countBodyD)↔_
  simp only [countBodyD_eval A P]
  rfl

theorem counted_total (w b u k:A.α):∃ca cc xa xc,CountedHist A P w b u k ca cc xa xc := by
  let ρ:=countEnv A w b u
  obtain ⟨ca,cc,hc⟩:=(B).singleton u
  obtain ⟨xa,xc,hx⟩:=(B).singleton A.zero
  have h0:feval E (push A.zero ρ) countPrefixD :=
    (countPrefix_eval A P _ _ _ _).mpr ⟨ca,cc,xa,xc,hc,hx,fun i hi=>False.elim (not_lt_zero A C0 _ hi)⟩
  have hs(i:A.α)(hi:feval E (push i ρ) countPrefixD):feval E (push (A.succ i) ρ) countPrefixD:=by
    obtain ⟨ca,cc,xa,xc,hc,hx,hrows⟩:=(countPrefix_eval A P _ _ _ _).mp hi
    obtain ⟨x,r,hnext⟩:=natStep_total A P w b (beta E ca cc i)
    obtain ⟨a,c,hprev,hnew⟩:=(B).append ca cc i r
    obtain ⟨d,e,hprev',hnew'⟩:=(B).append xa xc i x
    apply (countPrefix_eval A P _ _ _ _).mpr
    refine ⟨a,c,d,e,(hprev _ (zero_le A C0 _)).trans hc,
      (hprev' _ (zero_le A C0 _)).trans hx,?_⟩
    intro j hj
    rcases (lt_succ_cases A C0 _ _).mp hj with hj|rfl
    · rw [hprev _ (lt_le A _ _ hj),hprev' _ ((succ_le_lt A C0 _ _).mpr hj),
          hprev _ ((succ_le_lt A C0 _ _).mpr hj)]
      exact hrows j hj
    · change beta E a c (A.succ j)=r at hnew
      change beta E d e (A.succ j)=x at hnew'
      rw [hnew,hnew',hprev _ (ATG.PAResearch.L2525.le_refl A C0 _)]
      exact hnext
  exact (countPrefix_eval A P _ _ _ _).mp (I countPrefixD ρ h0 hs k)

theorem counted_success_exact (w b u k ca cc xa xc:A.α)
    (h:CountedHist A P w b u k ca cc xa xc):
    (∀i,ltP A i k→ltP A (beta E ca cc i) (beta E ca cc (A.succ i))) ↔
    (∀i,ltP A i k→NatField A P w b (beta E ca cc i)
      (beta E xa xc (A.succ i)) (beta E ca cc (A.succ i))):=by
  exact ⟨fun hs i hi=>(natStep_success A P _ _ _ _ _ (h.2.2 i hi)).mpr (hs i hi),
    fun hs i hi=>(natStep_success A P _ _ _ _ _ (h.2.2 i hi)).mp (hs i hi)⟩

#print axioms natStepD_eval
#print axioms natStep_total
#print axioms natStep_unique
#print axioms countBodyD_eval
#print axioms counted_total
#print axioms counted_success_exact

theorem counted_unique (w b u k ca cc xa xc da dc ya yc:A.α)
    (h:CountedHist A P w b u k ca cc xa xc)
    (h':CountedHist A P w b u k da dc ya yc):
    ∀i,leP A i k→beta E ca cc i=beta E da dc i∧beta E xa xc i=beta E ya yc i:=by
  let ρ:=compareEnv E k ca cc da dc
  have h0:feval E (push A.zero ρ) equalPrefixD:=
    (equalPrefixD_internal E H _).mpr (fun _=>h.1.trans h'.1.symm)
  have hs(i:A.α)(hi:feval E (push i ρ) equalPrefixD):feval E (push (A.succ i) ρ) equalPrefixD:=by
    apply (equalPrefixD_internal E H _).mpr
    intro hle
    have hlt:ltP A i k:=(succ_le_lt A C0 _ _).mp hle
    have he:beta E ca cc i=beta E da dc i:=
      (equalPrefixD_internal E H _).mp hi (lt_le A _ _ hlt)
    have hh:=h.2.2 i hlt
    rw [he] at hh
    exact (natStep_unique A P _ _ _ _ _ _ _ hh (h'.2.2 i hlt)).2
  have hc(i:A.α)(hi:leP A i k):beta E ca cc i=beta E da dc i:=
    (equalPrefixD_internal E H _).mp (I equalPrefixD ρ h0 hs i) hi
  intro i hi
  refine ⟨hc i hi,?_⟩
  rcases zero_or_succ A C0 i with rfl|⟨j,rfl⟩
  · exact h.2.1.trans h'.2.1.symm
  · have hj:ltP A j k:=(succ_le_lt A C0 _ _).mp hi
    have hh:=h.2.2 j hj
    rw [hc j (lt_le A _ _ hj)] at hh
    exact (natStep_unique A P _ _ _ _ _ _ _ hh (h'.2.2 j hj)).1

#print axioms counted_unique

-- Actual paid count guard: every accepted field consumes at least one bit.
-- Literal induction gives cursor[i] >= u+i even for nonstandard i.
def paidCursorD : DFormula :=
 .imp (dle (.var 0) (.var 1))
   (.ex (dand (dbeta (.var 4) (.var 5) (.var 1) (.var 0))
              (dle (.add (.var 3) (.var 1)) (.var 0))))

def paidEnv (k u ca cc:A.α):A.Env
 | 0=>k | 1=>u | 2=>ca | _=>cc

theorem paidCursor_eval (i k u ca cc:A.α):
    feval E (push i (paidEnv A k u ca cc)) paidCursorD↔
      (leP A i k→leP A (A.add u i) (beta E ca cc i)):=by
  unfold paidCursorD
  change (feval E _ (dle _ _)→∃j,feval E _ (dand _ _))↔_
  simp only [Arithmetic.dle_eval E H,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
  constructor
  · intro h hk
    obtain ⟨v,hv,hb⟩:=h hk
    rwa [hv] at hb
  · intro h hk
    exact ⟨_,rfl,h hk⟩

theorem counted_paid (w b u k ca cc xa xc:A.α)
    (h:CountedHist A P w b u k ca cc xa xc)
    (hs:∀i,ltP A i k→ltP A (beta E ca cc i) (beta E ca cc (A.succ i))):
    ∀i,leP A i k→leP A (A.add u i) (beta E ca cc i):=by
  let ρ:=paidEnv A k u ca cc
  have h0:feval E (push A.zero ρ) paidCursorD:=
    (paidCursor_eval A P _ _ _ _ _).mpr (fun _=>by
      rw [(C0).add0,h.1]
      exact ATG.PAResearch.L2525.le_refl A C0 _)
  have hstep(i:A.α)(hi:feval E (push i ρ) paidCursorD):
      feval E (push (A.succ i) ρ) paidCursorD:=by
    apply (paidCursor_eval A P _ _ _ _ _).mpr
    intro hn
    have hlt:ltP A i k:=(succ_le_lt A C0 _ _).mp hn
    have hp:leP A (A.add u i) (beta E ca cc i):=
      (paidCursor_eval A P _ _ _ _ _).mp hi (lt_le A _ _ hlt)
    have hstrict:=le_lt_trans A C0 _ _ _ hp (hs i hlt)
    rw [(C0).addS]
    exact (succ_le_lt A C0 _ _).mpr hstrict
  intro i hi
  exact (paidCursor_eval A P _ _ _ _ _).mp (I paidCursorD ρ h0 hstep i) hi

theorem counted_original_guard (w b u k ca cc xa xc:A.α)
    (h:CountedHist A P w b u k ca cc xa xc)
    (hu:leP A u b)
    (hs:∀i,ltP A i k→ltP A (beta E ca cc i) (beta E ca cc (A.succ i))):
    leP A (A.add u k) b:=by
  have he:=counted_paid A P w b u k ca cc xa xc h hs k (ATG.PAResearch.L2525.le_refl A C0 _)
  apply le_trans A C0 _ _ _ he
  rcases zero_or_succ A C0 k with rfl|⟨j,rfl⟩
  · rw [h.1];exact hu
  · have hj:ltP A j (A.succ j):=lt_self_succ A C0 _
    exact (field_cursor_advance A P _ _ _ _ _
      ((natStep_success A P _ _ _ _ _ (h.2.2 j hj)).mpr (hs j hj))).2

#print axioms counted_paid
#print axioms counted_original_guard
end ATG.PAResearch.R2601
