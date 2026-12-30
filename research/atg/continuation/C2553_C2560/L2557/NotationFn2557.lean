import NotationHistory2557
namespace ATG.PAResearch.L2557
open scoped Classical
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0

def histShift : TS
  | 0=>.var 0
  | 1=>.var 1
  | i+2=>.var (i+3)

def notationD {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1)) : DFormula :=
  .ex (.ex (dand (substF histShift (histBody A g h0 h1 b))
                  (dbeta (.var 1) (.var 0) (.var 3) (.var 2))))

def RecGraph {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k y:A.α) : Prop :=
  ∃a c,History A P g h0 h1 b x k a c ∧ y=beta E a c k

theorem notationD_eval {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (ρ:A.Env) :
    feval A ρ (notationD A g h0 h1 b) ↔
      RecGraph A P g h0 h1 b (fun i=>ρ (i.val+2)) (ρ 1) (ρ 0) := by
  rw [←feval_expanded A C0]
  unfold notationD RecGraph
  change (∃a c,feval E (push c (push a ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,histBody_eval A P,Arithmetic.dbeta_eval E H]
  rfl

theorem recGraph_total_unique {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k:A.α) :
    ∃y,RecGraph A P g h0 h1 b x k y ∧ ∀y',RecGraph A P g h0 h1 b x k y'→y'=y := by
  let ρ:A.Env:=fun i=>if h:i<n then x ⟨i,h⟩ else A.zero
  obtain ⟨a,c,h⟩:=history_exists A P g h0 h1 b ρ k
  have he:(fun i:Fin n=>ρ i.val)=x:=by funext i; simp [ρ,i.isLt]
  rw [he] at h
  refine ⟨beta E a c k,⟨a,c,h,rfl⟩,?_⟩
  rintro y' ⟨r,s,hr,hy⟩
  rw [hy]
  exact history_unique A P g h0 h1 b x k r s a c hr h k (ATG.PAResearch.L2525.le_refl A C0 _)

noncomputable def recRun {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k:A.α) : A.α :=
  Classical.choose (recGraph_total_unique A P g h0 h1 b x k)

theorem recRun_graph {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k y:A.α) :
    RecGraph A P g h0 h1 b x k y ↔ y=recRun A P g h0 h1 b x k := by
  have h:=Classical.choose_spec (recGraph_total_unique A P g h0 h1 b x k)
  exact ⟨h.2 y,fun he=>he.symm ▸ h.1⟩

noncomputable def notationFn {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1)) : LiteralFn A (n+1) where
  body:=notationD A g h0 h1 b
  run:=fun x=>recRun A P g h0 h1 b (fun i=>x i.succ) (x 0)
  exact:=by
    intro ρ
    rw [notationD_eval A P,recRun_graph A P]
    rfl

theorem recRun_zero {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) :
    recRun A P g h0 h1 b x A.zero=capRun A (g.run x) (b.run (fpush A.zero x)) := by
  obtain ⟨a,c,hh,he⟩:=(recRun_graph A P g h0 h1 b x A.zero _).mpr rfl
  rw [he,hh _ (zero_le A C0 _),row_zero]

theorem recRun_step {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k:A.α) (hk:k≠A.zero) :
    recRun A P g h0 h1 b x k =
      capRun A (if (E).rem k (twoA A)=A.zero then
        h0.run (fpush (recRun A P g h0 h1 b x ((Q).half k)) (fpush ((Q).half k) x))
      else h1.run (fpush (recRun A P g h0 h1 b x ((Q).half k)) (fpush ((Q).half k) x)))
      (b.run (fpush k x)) := by
  classical
  obtain ⟨a,c,hh,he⟩:=(recRun_graph A P g h0 h1 b x k _).mpr rfl
  have hu:leP A ((Q).half k) k:=lt_le A _ _ (half_lt A P k hk)
  have hp:beta E a c ((Q).half k)=recRun A P g h0 h1 b x ((Q).half k):=
    (recRun_graph A P g h0 h1 b x ((Q).half k) _).mp
      ⟨a,c,fun i hi=>hh i (le_trans A C0 _ _ _ hi hu),rfl⟩
  rw [he,hh _ (ATG.PAResearch.L2525.le_refl A C0 _)]
  simp only [rowRun,if_neg hk,hp]

#print axioms notationD_eval
#print axioms recGraph_total_unique
#print axioms notationFn
#print axioms recRun_step
end ATG.PAResearch.L2557
