import ArenaCheck2609
import MetaUnique2609
namespace ATG.PAResearch.R2609
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585 ATG.PAResearch.R2601
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def Projected (T:RowHistory A)(G:ArenaTables A)(K:A.α):Prop :=
  ∀i,ltP A i K→ opAt A P G i=ops A P T (A.succ i)∧
    leftAt A P G i=lhs A P T (A.succ i)∧rightAt A P G i=rhs A P T (A.succ i)∧
    varAt A P G i=vars A P T (A.succ i)

def ArenaAccepted (w b u cap K p e:A.α)(T:RowHistory A)(G:ArenaTables A)(a c r s:A.α):Prop :=
  NatField A P w b u K p ∧ leP A (A.add p K) b ∧
  HistOK A P T w b p K∧
  (∀i,ltP A i K→ltP A (curs A P T i) (curs A P T (A.succ i)))∧
  Projected A P T G K∧MetaHist A P G K a c r s∧NoDuplicate A P G K∧
  SizeCap A P K cap a c∧e=curs A P T K

-- Pure arithmetic acceptance graph on actual cursor, arena and metadata
-- tables. Slots 0 w,1 b,2 start,3 cap,4 count,5 p,6 end,
-- 7..16 row history table pairs,17..24 projected G,25..28 metadata.
def acceptEnv (w b u cap K p e:A.α)(T:RowHistory A)(G:ArenaTables A)(a c r s:A.α):A.Env
| 0=>w| 1 => b| 2 => u| 3 => cap| 4 => K| 5 => p| 6 => e
| 7=>T.ca| 8 => T.cc| 9 => T.oa| 10 => T.oc| 11 => T.la| 12 => T.lc| 13 => T.ra| 14 => T.rc| 15 => T.va| 16 => T.vc
| 17=>G.oa| 18 => G.oc| 19 => G.la| 20 => G.lc| 21 => G.ra| 22 => G.rc| 23 => G.va| 24 => G.vc
| 25=>a| 26 => c| 27 => r| _ => s

def acceptHistMap : TS
| 0=>.var 16| 1 => .var 15| 2 => .var 14| 3 => .var 13| 4 => .var 12| 5 => .var 11
| 6=>.var 10| 7 => .var 9| 8 => .var 8| 9 => .var 7| 10 => .var 4| 11 => .var 0| 12 => .var 1| _ => .var 5

def acceptMetaMap : TS
| 0=>.var 28 | 1=>.var 27 | 2=>.var 26 | 3=>.var 25 | 4=>.var 4
| 5=>.var 4 | 6=>.var 17 | 7=>.var 18 | 8=>.var 19 | 9=>.var 20 | 10=>.var 21 | 11=>.var 22 | 12=>.var 23 | _=>.var 24

def acceptHashMap : TS
| 0=>.var 4| 1 => .var 17| 2 => .var 18| 3 => .var 19| 4 => .var 20
| 5=>.var 21| 6 => .var 22| 7 => .var 23| _ => .var 24

def acceptCapMap : TS
| 0=>.var 4| 1 => .var 3| 2 => .var 25| _ => .var 26

def successD : DFormula :=
  dallBelow (.var 4) (.ex (.ex
    (dand (dbeta (.var 10) (.var 11) (.var 2) (.var 1))
      (dand (dbeta (.var 10) (.var 11) (.succ (.var 2)) (.var 0))
            (dlt (.var 1) (.var 0))))))

def eqAcrossD (a c p q i j:PATerm):DFormula :=
  .ex (dand (dbeta (liftT a) (liftT c) (liftT i) (.var 0))
             (dbeta (liftT p) (liftT q) (liftT j) (.var 0)))

theorem eqAcross_eval (ρ:A.Env)(a c p q i j:PATerm):
    feval E ρ (eqAcrossD a c p q i j)↔
      beta E (teval E ρ a) (teval E ρ c) (teval E ρ i)=
      beta E (teval E ρ p) (teval E ρ q) (teval E ρ j):=by
  unfold eqAcrossD
  change (∃v,feval E (push v ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.liftT_eval]
  exact ⟨fun ⟨v,h,h'⟩=>h.symm.trans h',fun h=>⟨_,rfl,h⟩⟩

def projectedD : DFormula :=
  dallBelow (.var 4)
    (dand (eqAcrossD (.var 18) (.var 19) (.var 10) (.var 11) (.var 0) (.succ (.var 0)))
      (dand (eqAcrossD (.var 20) (.var 21) (.var 12) (.var 13) (.var 0) (.succ (.var 0)))
        (dand (eqAcrossD (.var 22) (.var 23) (.var 14) (.var 15) (.var 0) (.succ (.var 0)))
              (eqAcrossD (.var 24) (.var 25) (.var 16) (.var 17) (.var 0) (.succ (.var 0))))))

def arenaAcceptD : DFormula :=
  dand (natAt (.var 0) (.var 1) (.var 2) (.var 4) (.var 5))
    (dand (dle (.add (.var 5) (.var 4)) (.var 1))
      (dand (substF acceptHistMap historyBodyD)
        (dand successD
          (dand projectedD
            (dand (substF acceptMetaMap metaBodyD)
              (dand (substF acceptHashMap hashD)
                (dand (substF acceptCapMap sizeCapD) (dbeta (.var 7) (.var 8) (.var 4) (.var 6)))))))))

theorem arenaAcceptD_eval (w b u cap K p e:A.α)(T:RowHistory A)(G:ArenaTables A)(a c r s:A.α):
    feval E (acceptEnv A w b u cap K p e T G a c r s) arenaAcceptD↔
      ArenaAccepted A P w b u cap K p e T G a c r s:=by
  let ρ:=acceptEnv A w b u cap K p e T G a c r s
  unfold arenaAcceptD ArenaAccepted
  simp only [Arithmetic.dand_eval,natAt_eval A P,Arithmetic.dle_eval E H,Arithmetic.substF_eval,
    Arithmetic.dbeta_eval E H]
  have hh:Arithmetic.envT E ρ acceptHistMap=histBodyEnv A w b p K T:=by
    funext i;rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  have hm:Arithmetic.envT E ρ acceptMetaMap=
    push s (push r (push c (push a (push K (metaEnv A G K))))) :=by
    funext i;rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  have hk:Arithmetic.envT E ρ acceptHashMap=push K (tableEnv A G):=by
    funext i;rcases i with _|_|_|_|_|_|_|_|i <;> rfl
  have hc:Arithmetic.envT E ρ acceptCapMap=sizeCapEnv A K cap a c:=by
    funext i;rcases i with _|_|_|i <;> rfl
  have hp:feval E ρ projectedD↔Projected A P T G K:=by
    unfold projectedD Projected
    rw [Arithmetic.dallBelow_eval E H]
    have he(i:A.α):feval E (push i ρ)
      (dand (eqAcrossD (.var 18) (.var 19) (.var 10) (.var 11) (.var 0) (.succ (.var 0)))
      (dand (eqAcrossD (.var 20) (.var 21) (.var 12) (.var 13) (.var 0) (.succ (.var 0)))
        (dand (eqAcrossD (.var 22) (.var 23) (.var 14) (.var 15) (.var 0) (.succ (.var 0)))
              (eqAcrossD (.var 24) (.var 25) (.var 16) (.var 17) (.var 0) (.succ (.var 0))))))↔
      (opAt A P G i=ops A P T (A.succ i)∧leftAt A P G i=lhs A P T (A.succ i)∧
       rightAt A P G i=rhs A P T (A.succ i)∧varAt A P G i=vars A P T (A.succ i)):=by
      simp only [Arithmetic.dand_eval,eqAcross_eval A P]
      rfl
    simp only [he]
    rfl
  have hs:feval E ρ successD↔∀i,ltP A i K→ltP A (curs A P T i) (curs A P T (A.succ i)):=by
    unfold successD
    rw [Arithmetic.dallBelow_eval E H]
    constructor
    · intro h i hi
      obtain ⟨x,y,hy⟩:=h i hi
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,
        Arithmetic.dlt_eval E H] at hy
      have hh:=hy.2.2
      rwa [hy.1,hy.2.1] at hh
    · intro h i hi
      refine ⟨curs A P T i,curs A P T (A.succ i),?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,
        Arithmetic.dlt_eval E H]
      exact ⟨rfl,rfl,h i hi⟩
  change (_∧_∧feval E (Arithmetic.envT E ρ _) _∧feval E ρ successD∧feval E ρ projectedD∧
      feval E (Arithmetic.envT E ρ _) _∧feval E (Arithmetic.envT E ρ _) _∧feval E (Arithmetic.envT E ρ _) _∧_)↔_
  rw [hh,hm,hk,hc,historyBody_eval A P,hs,hp]
  have hm' := metaBody_eval A P G K K a c r s
  have hk' := hashD_eval A P G K
  have hc' := sizeCapD_eval A P K cap a c
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    exact ⟨h1,h2,h3,h4,h5,hm'.mp h6,hk'.mp h7,hc'.mp h8,h9⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    exact ⟨h1,h2,h3,h4,h5,hm'.mpr h6,hk'.mpr h7,hc'.mpr h8,h9⟩

#print axioms arenaAcceptD_eval

theorem arenaAccepted_source (w b u cap K p e:A.α)(T:RowHistory A)(G:ArenaTables A)(a c r s:A.α)
    (h:ArenaAccepted A P w b u cap K p e T G a c r s):
    ParsedArenaRows A P G w b K T.ca T.cc∧ArenaOK A P G K:=by
  obtain ⟨_,_,hist,hs,hproj,_,_,_,_⟩:=h
  have hrows:ParsedArenaRows A P G w b K T.ca T.cc:=by
    intro i hi
    obtain ⟨ho,hl,hr,hv⟩:=hproj i hi
    rw [ho,hl,hr,hv]
    exact (rowStep_success A P _ _ _ _ _ _ _ _ _ (hist.2.2.2.2.2 i hi)).mpr (hs i hi)
  exact ⟨hrows,parsed_arena_ok A P G w b K T.ca T.cc hrows⟩

-- Direct accepted graph -> R2585 arena value existence.
theorem accepted_arena_valuation (w b u cap K p e va vc:A.α)(T:RowHistory A)(G:ArenaTables A)
    (a c r s:A.α)(h:feval E (acceptEnv A w b u cap K p e T G a c r s) arenaAcceptD):
    ∃x y,ArenaHist A P G va vc K x y :=
  arena_valuation_completion A P G va vc K
    (arenaAccepted_source A P w b u cap K p e T G a c r s
      ((arenaAcceptD_eval A P _ _ _ _ _ _ _ _ _ _ _ _ _).mp h)).2

#print axioms arenaAccepted_source
#print axioms accepted_arena_valuation
end ATG.PAResearch.R2609
