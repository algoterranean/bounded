import PABetaFinal2525
namespace ATG.PAResearch.R2577
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push teval)
variable (A : Arithmetic) (P : ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

structure GateTables (A : Arithmetic) where
  la : A.α
  lc : A.α
  ra : A.α
  rc : A.α
  sa : A.α
  sc : A.α
  ta : A.α
  tc : A.α

def tableEnv (G : GateTables A) : A.Env
| 0=>G.la | 1=>G.lc | 2=>G.ra | 3=>G.rc
| 4=>G.sa | 5=>G.sc | 6=>G.ta | _=>G.tc

def bitRel (y:A.α) (p:Prop) : Prop := (p∧y=oneA A)∨(¬p∧y=A.zero)

def bitD (o:PATerm) (p:DFormula):DFormula :=
  dor (dand p (.eq o (.succ .zero))) (dand (.neg p) (.eq o .zero))

theorem bitD_eval (ρ:A.Env) (o:PATerm) (p:DFormula):
    feval E ρ (bitD o p)↔bitRel A (teval E ρ o) (feval E ρ p) := by
  unfold bitD bitRel
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval]
  rfl

theorem bitRel_exists (p:Prop):∃ y,bitRel A y p := by
  classical
  by_cases hp:p
  · exact ⟨oneA A,Or.inl ⟨hp,rfl⟩⟩
  · exact ⟨A.zero,Or.inr ⟨hp,rfl⟩⟩

-- Row i introduces actual variable number base+i+1 and two signed
-- previously available literal indices from paid beta-coded descriptor tables.
-- Free slots i,base,a,c,LA,LC,RA,RC,SA,SC,TA,TC.
-- Existential values l,r,sl,sr,x,y,z in that order.
def rowMatrix : DFormula :=
  dand
    (dand (dand (dbeta (.var 11) (.var 12) (.var 7) (.var 6))
                (dbeta (.var 13) (.var 14) (.var 7) (.var 5)))
          (dand (dbeta (.var 15) (.var 16) (.var 7) (.var 4))
                (dbeta (.var 17) (.var 18) (.var 7) (.var 3))))
    (dand
      (dand (dbeta (.var 9) (.var 10) (.var 6) (.var 2))
            (dbeta (.var 9) (.var 10) (.var 5) (.var 1)))
      (dand
        (dbeta (.var 9) (.var 10) (.succ (.add (.var 8) (.var 7))) (.var 0))
        (bitD (.var 0) (dand (.eq (.var 2) (.var 4)) (.eq (.var 1) (.var 3))))))

def rowD : DFormula := .ex (.ex (.ex (.ex (.ex (.ex (.ex rowMatrix))))))

noncomputable def idxL (G:GateTables A) (i:A.α) : A.α := beta E G.la G.lc i
noncomputable def idxR (G:GateTables A) (i:A.α) : A.α := beta E G.ra G.rc i
noncomputable def signL (G:GateTables A) (i:A.α) : A.α := beta E G.sa G.sc i
noncomputable def signR (G:GateTables A) (i:A.α) : A.α := beta E G.ta G.tc i

def GateOK (G:GateTables A) (base K:A.α) : Prop :=
  ∀ i,ltP A i K →
    leP A (idxL A P G i) (A.add base i) ∧ leP A (idxR A P G i) (A.add base i) ∧
    (signL A P G i=A.zero∨signL A P G i=oneA A) ∧
    (signR A P G i=A.zero∨signR A P G i=oneA A)

def RowTruth (G:GateTables A) (base a c i:A.α) : Prop :=
  bitRel A (beta E a c (A.succ (A.add base i)))
    ((beta E a c (idxL A P G i)=signL A P G i) ∧
     (beta E a c (idxR A P G i)=signR A P G i))

def rowEnv (G:GateTables A) (base a c i:A.α) : A.Env :=
  push i (push base (push a (push c (tableEnv A G))))

theorem rowD_eval (G:GateTables A) (base a c i:A.α) :
    feval E (rowEnv A G base a c i) rowD ↔ RowTruth A P G base a c i := by
  unfold rowD RowTruth
  change (∃ l r sl sr x y z,feval E
    (push z (push y (push x (push sr (push sl (push r (push l (rowEnv A G base a c i)))))))) rowMatrix) ↔ _
  simp only [rowMatrix,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,bitD_eval A P]
  simp [rowEnv,tableEnv,teval,push,Arithmetic.feval,idxL,idxR,signL,signR]
  constructor
  · rintro ⟨l,r,sl,sr,⟨⟨hl,hr⟩,hs,ht⟩,x,y,⟨hx,hy⟩,hv⟩
    subst l; subst r; subst sl; subst sr; subst x; subst y
    exact hv
  · intro hv
    exact ⟨_,_,_,_,⟨⟨rfl,rfl⟩,rfl,rfl⟩,_,_,⟨rfl,rfl⟩,hv⟩


-- k,K,base,oldA,oldC, followed by eight gate-descriptor parameters.
-- Witnesses a,c are the two beta codes for the extended assignment.
def prefixRowMap : TS
  | 0=>.var 0
  | 1=>.var 5
  | 2=>.var 2
  | 3=>.var 1
  | j+4=>.var (j+8)

def oldPrefixD : DFormula :=
  dallBelow (.succ (.var 4))
    (.ex (dand (dbeta (.var 7) (.var 8) (.var 1) (.var 0))
               (dbeta (.var 3) (.var 2) (.var 1) (.var 0))))

def prefixBodyD : DFormula :=
  dand oldPrefixD (dallBelow (.var 2) (substF prefixRowMap rowD))

def prefixD : DFormula :=
  .imp (dle (.var 0) (.var 1)) (.ex (.ex prefixBodyD))

def prefixEnv (G:GateTables A) (K base oldA oldC:A.α) : A.Env :=
  push K (push base (push oldA (push oldC (tableEnv A G))))

def GateHist (G:GateTables A) (base oldA oldC k a c:A.α) : Prop :=
  (∀ j,leP A j base→beta E a c j=beta E oldA oldC j) ∧
  ∀ i,ltP A i k→RowTruth A P G base a c i

theorem prefixBody_eval (G:GateTables A) (K base oldA oldC k a c:A.α) :
    feval E (push c (push a (push k (prefixEnv A G K base oldA oldC)))) prefixBodyD ↔
      GateHist A P G base oldA oldC k a c := by
  unfold prefixBodyD GateHist
  rw [Arithmetic.dand_eval,Arithmetic.dallBelow_eval E H]
  constructor
  · rintro ⟨old,rows⟩
    refine ⟨?_,?_⟩
    · intro j hj
      unfold oldPrefixD at old
      rw [Arithmetic.dallBelow_eval E H] at old
      have hp:=old j ((lt_succ_le A C0 _ _).mpr hj)
      obtain ⟨x,hx⟩:=hp
      rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H] at hx
      exact hx.2.symm.trans hx.1
    · intro i hi
      have hr:=rows i hi
      rw [Arithmetic.substF_eval] at hr
      have hm : Arithmetic.envT E
          (push i (push c (push a (push k (prefixEnv A G K base oldA oldC))))) prefixRowMap =
          rowEnv A G base a c i := by
        funext j
        rcases j with _|_|_|_|j <;> rfl
      rw [hm] at hr
      exact (rowD_eval A P G base a c i).mp hr
  · rintro ⟨old,rows⟩
    constructor
    · unfold oldPrefixD
      rw [Arithmetic.dallBelow_eval E H]
      intro j hj
      refine ⟨beta E a c j,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H]
      exact ⟨old j ((lt_succ_le A C0 _ _).mp hj),rfl⟩
    · intro i hi
      rw [Arithmetic.substF_eval]
      have hm : Arithmetic.envT E
          (push i (push c (push a (push k (prefixEnv A G K base oldA oldC))))) prefixRowMap =
          rowEnv A G base a c i := by
        funext j
        rcases j with _|_|_|_|j <;> rfl
      rw [hm]
      exact (rowD_eval A P G base a c i).mpr (rows i hi)

theorem prefixD_eval (G:GateTables A) (K base oldA oldC k:A.α) :
    feval E (push k (prefixEnv A G K base oldA oldC)) prefixD ↔
      (leP A k K→∃ a c,GateHist A P G base oldA oldC k a c) := by
  unfold prefixD
  change (feval E _ (dle _ _)→∃a c,feval E (push c (push a (push k (prefixEnv A G K base oldA oldC)))) prefixBodyD)↔_
  rw [Arithmetic.dle_eval E H]
  simp only [prefixBody_eval A P]
  rfl

theorem gateBase (G:GateTables A) (base oldA oldC:A.α) :
    GateHist A P G base oldA oldC A.zero oldA oldC :=
  ⟨fun _ _=>rfl,fun i hi=>False.elim (not_lt_zero A C0 i hi)⟩

-- Actual PA beta extension constructs a valuation for the next fresh AND
-- variable; every older literal value (not merely used names) stays unchanged.
theorem gateExtend (G:GateTables A) (base oldA oldC K k a c:A.α)
    (hg:GateOK A P G base K) (hk:ltP A k K)
    (hh:GateHist A P G base oldA oldC k a c) :
    ∃r s,GateHist A P G base oldA oldC (A.succ k) r s := by
  obtain ⟨hL,hR,_,_⟩:=hg k hk
  obtain ⟨x,hx⟩:=bitRel_exists A
    ((beta E a c (idxL A P G k)=signL A P G k) ∧
     (beta E a c (idxR A P G k)=signR A P G k))
  obtain ⟨r,s,hprev,hnew⟩:=(B).append a c (A.add base k) x
  refine ⟨r,s,?_⟩
  constructor
  · intro j hj
    exact (hprev j (le_trans A C0 _ _ _ hj (add_ge_left A _ _))).trans (hh.1 j hj)
  · intro i hi
    rcases (lt_succ_cases A C0 i k).mp hi with hlt|rfl
    · have hg' := hg i (lt_trans A C0 _ _ _ hlt hk)
      have hb : ltP A (A.add base i) (A.add base k) := add_lt_mono_left A C0 i k base hlt
      have hli := le_trans A C0 _ _ _ hg'.1 (lt_le A _ _ hb)
      have hri := le_trans A C0 _ _ _ hg'.2.1 (lt_le A _ _ hb)
      have hzi := (succ_le_lt A C0 _ _).mpr hb
      unfold RowTruth
      rw [hprev _ hzi,hprev _ hli,hprev _ hri]
      exact hh.2 i hlt
    · unfold RowTruth
      change beta E r s (A.succ (A.add base i))=x at hnew
      rw [hnew,hprev _ hL,hprev _ hR]
      exact hx

theorem gate_valuation_completion (G:GateTables A) (base oldA oldC K:A.α)
    (hg:GateOK A P G base K) :
    ∃a c,GateHist A P G base oldA oldC K a c := by
  let ρ:=prefixEnv A G K base oldA oldC
  have hb:feval E (push A.zero ρ) prefixD :=
    (prefixD_eval A P G K base oldA oldC _).mpr
      (fun _=>⟨oldA,oldC,gateBase A P G base oldA oldC⟩)
  have hs(k:A.α)(h:feval E (push k ρ) prefixD):feval E (push (A.succ k) ρ) prefixD := by
    apply (prefixD_eval A P G K base oldA oldC _).mpr
    intro hle
    have hk := (succ_le_lt A C0 _ _).mp hle
    obtain ⟨a,c,hac⟩:=(prefixD_eval A P G K base oldA oldC _).mp h (lt_le A _ _ hk)
    exact gateExtend A P G base oldA oldC K k a c hg hk hac
  exact (prefixD_eval A P G K base oldA oldC _).mp (I prefixD ρ hb hs K)
    (ATG.PAResearch.L2525.le_refl A C0 K)

#print axioms rowD_eval
#print axioms prefixD_eval
#print axioms gate_valuation_completion

theorem bitRel_unique {x y:A.α} {p:Prop} (hx:bitRel A x p) (hy:bitRel A y p) : x=y := by
  rcases hx with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases hy with ⟨h',rfl⟩|⟨h',rfl⟩
  · rfl
  · exact False.elim (h' h)
  · exact False.elim (h h')
  · rfl

theorem gate_hist_boolean (G:GateTables A) (base oldA oldC K a c:A.α)
    (hh:GateHist A P G base oldA oldC K a c)
    (old:∀ j,leP A j base→beta E oldA oldC j=A.zero∨beta E oldA oldC j=oneA A) :
    ∀ j,leP A j (A.add base K)→beta E a c j=A.zero∨beta E a c j=oneA A := by
  intro j hj
  by_cases hb:leP A j base
  · rw [hh.1 j hb]
    exact old j hb
  · have hlt:ltP A base j:=by
      rcases trichotomy A C0 base j with h|h|h
      · exact h
      · subst j; exact False.elim (hb (le_refl A C0 _))
      · exact False.elim (hb (lt_le A _ _ h))
    obtain ⟨i,hi⟩:=hlt
    have hi' : leP A (A.succ i) K :=
      add_le_cancel_left A C0 _ _ base (by rw [hi]; exact hj)
    have hK:ltP A i K := (succ_le_lt A C0 _ _).mp hi'
    have hr:=hh.2 i hK
    unfold RowTruth bitRel at hr
    rw [(C0).addS] at hi
    rw [←hi]
    exact hr.elim (fun h=>Or.inr h.2) (fun h=>Or.inl h.2)

def eqValPrefixD : DFormula :=
  .imp (dle (.var 0) (.var 6))
    (dallBelow (.succ (.add (.var 1) (.var 0)))
      (.ex (dand
        (dbeta (.var 4) (.var 5) (.var 1) (.var 0))
        (dbeta (.var 6) (.var 7) (.var 1) (.var 0)))))

def eqEnv (base a c r s K:A.α) : A.Env
| 0=>base | 1=>a | 2=>c | 3=>r | 4=>s | _=>K

theorem eqValPrefix_eval (base a c r s K k:A.α) :
    feval E (push k (eqEnv A base a c r s K)) eqValPrefixD ↔
      (leP A k K→∀ j,leP A j (A.add base k)→beta E a c j=beta E r s j) := by
  unfold eqValPrefixD
  change (feval E _ (dle _ _)→feval E _ (dallBelow _ _))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.dallBelow_eval E H]
  constructor
  · intro h hk j hj
    obtain ⟨v,hv⟩:=h hk j ((lt_succ_le A C0 _ _).mpr hj)
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H] at hv
    exact hv.1.symm.trans hv.2
  · intro h hk j hj
    refine ⟨beta E a c j,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H]
    exact ⟨rfl,h hk j ((lt_succ_le A C0 _ _).mp hj)⟩

theorem gate_valuation_unique (G:GateTables A) (base oldA oldC K a c r s:A.α)
    (hg:GateOK A P G base K)
    (h1:GateHist A P G base oldA oldC K a c)
    (h2:GateHist A P G base oldA oldC K r s) :
    ∀ j,leP A j (A.add base K)→beta E a c j=beta E r s j := by
  let ρ:=eqEnv A base a c r s K
  have hb:feval E (push A.zero ρ) eqValPrefixD :=
    (eqValPrefix_eval A P base a c r s K _).mpr (fun _ j hj=>by
      rw [(C0).add0] at hj
      exact (h1.1 j hj).trans (h2.1 j hj).symm)
  have hs (k:A.α)(hk:feval E (push k ρ) eqValPrefixD):
      feval E (push (A.succ k) ρ) eqValPrefixD := by
    apply (eqValPrefix_eval A P base a c r s K _).mpr
    intro hk' j hj
    have hlt:ltP A k K := (succ_le_lt A C0 _ _).mp hk'
    have hp:∀j,leP A j (A.add base k)→beta E a c j=beta E r s j :=
      (eqValPrefix_eval A P base a c r s K _).mp hk (lt_le A _ _ hlt)
    rw [(C0).addS] at hj
    rcases (le_succ_cases A C0 _ _).mp hj with hj|rfl
    · exact hp j hj
    · obtain ⟨hL,hR,_,_⟩:=hg k hlt
      have ha:=h1.2 k hlt
      have hb:=h2.2 k hlt
      unfold RowTruth at ha hb
      rw [hp _ hL,hp _ hR] at ha
      exact bitRel_unique A ha hb
  exact (eqValPrefix_eval A P base a c r s K _).mp (I eqValPrefixD ρ hb hs K)
    (ATG.PAResearch.L2525.le_refl A C0 K)

#print axioms gate_hist_boolean
#print axioms eqValPrefix_eval
#print axioms gate_valuation_unique
end ATG.PAResearch.R2577
