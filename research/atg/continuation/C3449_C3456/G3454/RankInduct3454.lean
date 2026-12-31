import LengthInduct3454
import PaperIRankFormula
namespace G3446
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def ltM (M:Model)(x y:M.Num):Prop:=M.le x y ∧ x≠y
def scM (M:Model)(x:M.Num):M.Num:=M.add x M.one
def rbit (M:Model)(W:M.Str)(b i j:M.Num):Prop:=M.bit (M.add (M.mul i b) j) W

structure RankOrder (M:Model):Prop where
  zero_mul : ∀x,M.mul M.zero x=M.zero
  zero_add : ∀x,M.add M.zero x=x
  trich : ∀x y,ltM M x y ∨ x=y ∨ ltM M y x
  lttrans : ∀x y z,ltM M x y→ltM M y z→ltM M x z
  succ_bound : ∀x y,M.le (scM M x) y→ltM M x y

def rankLocalM (M:Model)(q b:M.Num)(W:M.Str):Prop:=
  M.le (M.mul (scM M (scM M q)) b) (M.length W) ∧ M.le M.one b ∧
  (∀j,ltM M j b→¬M.bit j W) ∧
  rbit M W b (scM M q) M.zero ∧
  ∀i,ltM M i (scM M q)→∃p,ltM M p b∧
    ¬rbit M W b i p∧rbit M W b (scM M i) p∧
    (∀j,ltM M j p→(rbit M W b i j↔rbit M W b (scM M i) j))∧
    ∀j,ltM M p j→ltM M j b→ rbit M W b i j∧¬rbit M W b (scM M i) j

def rankEnvM (M:Model)(q b:M.Num):NEnv M:=fun i=>if i=0 then q else b

theorem literalRank_exact (M:Model)(H:OrderFacts M)(J:RankOrder M)(q b:M.Num)(W:M.Str):
    Eval M (rankEnvM M q b) (fun _=>W) rankFormula↔rankLocalM M q b W := by
  simp only [rankFormula,rankLocalM,rbit,rankAddr,rankEnvM,scM,ltM,Eval,ATG.TwoSorted.evalTerm,ATG.TwoSorted.push,
    all,existsN,free,len,PaperI.NativeFormula.le,PaperI.NativeFormula.lt,bit,PaperI.NativeFormula.and,imp,
    PaperI.NativeFormula.not,PaperI.NativeFormula.iff,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,
    PaperI.NativeFormula.zero,PaperI.NativeFormula.one,succ,if_pos,if_false,show (1:Nat)≠0 from by decide]
  -- The first four fields are the exact common grammar. The bounded
  -- pivot guard in the literal syntax is rewritten by strict transitivity.
  constructor
  · rintro ⟨hsize,hb,hzero,htop,hstep⟩
    refine ⟨hsize,hb,fun j hj=>hzero j hj.1 hj,htop,?_⟩
    intro i hi
    obtain ⟨p,_,hp,h0,h1,hpre,hpost⟩:=hstep i hi.1 hi
    refine ⟨p,hp,h0,h1,?_,?_⟩
    · intro j hj
      have jB:=J.lttrans _ _ _ hj hp
      exact ⟨(hpre j jB.1 hj).1,(hpre j jB.1 hj).2⟩
    · intro j hj hjb
      exact hpost j hjb.1 ⟨hj,hjb⟩
  · rintro ⟨hsize,hb,hzero,htop,hstep⟩
    refine ⟨hsize,hb,fun j _ hj=>hzero j hj,htop,?_⟩
    intro i _ hi
    obtain ⟨p,hp,h0,h1,hpre,hpost⟩:=hstep i hi
    refine ⟨p,hp.1,hp,h0,h1,?_,?_⟩
    · intro j _ hj
      exact ⟨(hpre j hj).mp,(hpre j hj).mpr⟩
    · intro j _ hj
      exact hpost j hj.1 hj.2

def sameRank (M:Model)(R S:M.Str)(b i:M.Num):Prop:=
  ∀j,ltM M j b→(rbit M R b i j↔rbit M S b i j)

theorem rankCopy_base (M:Model)(J:RankOrder M)(q b:M.Num)(R S:M.Str)
    (h:rankLocalM M q b R)(h':rankLocalM M q b S):sameRank M R S b M.zero:=by
  intro j hj
  unfold rbit
  rw [J.zero_mul,J.zero_add]
  exact ⟨fun hb=>False.elim (h.2.2.1 j hj hb),fun hb=>False.elim (h'.2.2.1 j hj hb)⟩

theorem rankCopy_step (M:Model)(J:RankOrder M)(q b i:M.Num)(R S:M.Str)
    (h:rankLocalM M q b R)(h':rankLocalM M q b S)(hi:ltM M i (scM M q))
    (he:sameRank M R S b i):sameRank M R S b (scM M i):=by
  obtain ⟨p,hp,h0,h1,hpre,hpost⟩:=h.2.2.2.2 i hi
  obtain ⟨p',hp',h0',h1',hpre',hpost'⟩:=h'.2.2.2.2 i hi
  have ep:p=p':=by
    rcases J.trich p p' with hlt|heq|hgt
    · exact False.elim (h0' ((he p' hp').mp (hpost p' hlt hp').1))
    · exact heq
    · exact False.elim (h0 ((he p hp).mpr (hpost' p hgt hp).1))
  subst p'
  intro j hj
  rcases J.trich j p with hlt|heq|hgt
  · exact (hpre j hlt).symm.trans ((he j hj).trans (hpre' j hlt))
  · subst j;exact ⟨fun _=>h1',fun _=>h1⟩
  · exact ⟨fun hh=>False.elim ((hpost j hgt hj).2 hh),
           fun hh=>False.elim ((hpost' j hgt hj).2 hh)⟩

/-- Exact old rank-copy induction formula, not an assumed predicate. -/
def rankCopyFormula:Formula:=
  (imp (PaperI.NativeFormula.le (free 0) (succ (free 1)))
    (all (free 2) fun j=>imp (PaperI.NativeFormula.lt j (free 2))
      (PaperI.NativeFormula.iff (bit (rankAddr (free 2) (free 0) j) 0)
           (bit (rankAddr (free 2) (free 0) j) 1)))) 0

def copyNum (M:Model)(q b:M.Num):NEnv M:=fun j=>if j=0 then q else b
def copyStr (M:Model)(R S:M.Str):SEnv M:=fun j=>if j=0 then R else S

theorem rankCopyFormula_exact (M:Model)(q b i:M.Num)(R S:M.Str):
    Eval M (ATG.TwoSorted.push i (copyNum M q b)) (copyStr M R S) rankCopyFormula↔
      (M.le i (scM M q)→sameRank M R S b i):=by
  simp only [rankCopyFormula,imp,PaperI.NativeFormula.le,free,succ,all,PaperI.NativeFormula.lt,
    PaperI.NativeFormula.iff,PaperI.NativeFormula.and,bit,rankAddr,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,
    PaperI.NativeFormula.one,Eval,ATG.TwoSorted.evalTerm,ATG.TwoSorted.push,copyNum,copyStr,scM,sameRank,rbit,
    ltM,if_pos,if_false,show (1:Nat)≠0 from by decide]
  apply imp_congr Iff.rfl
  constructor
  · intro h j hj;exact ⟨(h j hj.1 hj).1,(h j hj.1 hj).2⟩
  · intro h j _ hj;exact ⟨(h j hj).mp,(h j hj).mpr⟩

/-- Local literal induction premises checked in any arithmetic model with
the indicated elementary order laws. Invoke actual literal_num_induction
for this concrete formula, not full PA induction. -/
theorem rankCopy_base_formula (M:Model)(J:RankOrder M)(q b:M.Num)(R S:M.Str)
    (h:rankLocalM M q b R)(h':rankLocalM M q b S):
    Eval M (ATG.TwoSorted.push M.zero (copyNum M q b)) (copyStr M R S) rankCopyFormula :=
  (rankCopyFormula_exact M q b M.zero R S).mpr (fun _=>rankCopy_base M J q b R S h h')

theorem rankCopy_step_formula (M:Model)(q b:M.Num)(R S:M.Str)
    (h:rankLocalM M q b R)(h':rankLocalM M q b S)(J:RankOrder M)(i:M.Num)
    (hp:Eval M (ATG.TwoSorted.push i (copyNum M q b)) (copyStr M R S) rankCopyFormula):
    Eval M (ATG.TwoSorted.push (scM M i) (copyNum M q b)) (copyStr M R S) rankCopyFormula:=by
  apply (rankCopyFormula_exact M q b (scM M i) R S).mpr
  intro hle
  have hi:=J.succ_bound _ _ hle
  exact rankCopy_step M J q b i R S h h' hi ((rankCopyFormula_exact M q b i R S).mp hp hi.1)

#print axioms literalRank_exact
#print axioms rankCopy_base
#print axioms rankCopy_step
#print axioms rankCopyFormula_exact
#print axioms rankCopy_base_formula
#print axioms rankCopy_step_formula
end
end G3446
