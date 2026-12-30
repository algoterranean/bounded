import Composition2557
namespace ATG.PAResearch.L2557
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0

def fpush {α:Type _} {n:Nat} (v:α) (x:Fin n→α):Fin (n+1)→α := Fin.cases v x

noncomputable def capRun (r b:A.α):A.α := by classical exact if leP A r b then r else A.zero

def capD (r b o:PATerm):DFormula :=
  dor (dand (dle r b) (.eq o r)) (dand (.neg (dle r b)) (.eq o .zero))

include P in
theorem capD_eval (ρ:A.Env) (r b o:PATerm) :
    feval E ρ (capD r b o) ↔ Arithmetic.teval E ρ o=
      capRun A (Arithmetic.teval E ρ r) (Arithmetic.teval E ρ b) := by
  classical
  unfold capD capRun
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H]
  change ((leP A _ _ ∧ _=_)∨(¬feval E ρ (dle r b)∧_=A.zero))↔_
  rw [Arithmetic.dle_eval E H]
  change ((leP A _ _ ∧ _=_)∨(¬leP A _ _∧_=A.zero))↔_
  by_cases h:leP A (Arithmetic.teval E ρ r) (Arithmetic.teval E ρ b) <;> simp [h]

noncomputable def rowRun {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k r s:A.α):A.α := by
  classical
  let u:=(Q).half k
  let v:=beta E r s u
  let raw:=if k=A.zero then g.run x else
      if (E).rem k (twoA A)=A.zero then h0.run (fpush v (fpush u x))
      else h1.run (fpush v (fpush u x))
  exact capRun A raw (b.run (fpush k x))

-- Context output0,k1,a2,c3,parameters4,... . Four existential locals
-- u (half), v (previous result), raw, bound are pushed in that order.
def rowD {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1)) : DFormula :=
  let xs:Fin n→PATerm:=fun i=>.var (i.val+8)
  let zeroCase:=dand (.eq (.var 5) .zero) (call A g (.var 1) xs)
  let par:=drem (.var 5) twoT .zero
  let even:=dand par (call A h0 (.var 1) (fpush (.var 2) (fpush (.var 3) xs)))
  let odd:=dand (.neg par) (call A h1 (.var 1) (fpush (.var 2) (fpush (.var 3) xs)))
  let nonzero:=dand (.neg (.eq (.var 5) .zero))
    (dand (dand (halfD (.var 5) (.var 3)) (dbeta (.var 6) (.var 7) (.var 3) (.var 2)))
      (dor even odd))
  .ex (.ex (.ex (.ex (dand (dand (dor zeroCase nonzero)
    (call A b (.var 0) (fpush (.var 5) xs)))
    (capD (.var 1) (.var 0) (.var 4))))))

def rowEnv {n:Nat} (x:Fin n→A.α) (o k r s:A.α) : A.Env
  | 0=>o
  | 1=>k
  | 2=>r
  | 3=>s
  | i+4=>if h:i<n then x ⟨i,h⟩ else A.zero

theorem rowD_eval {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (ρ:A.Env) :
    feval E ρ (rowD A g h0 h1 b) ↔
      ρ 0=rowRun A P g h0 h1 b (fun i=>ρ (i.val+4)) (ρ 1) (ρ 2) (ρ 3) := by
  classical
  unfold rowD
  change (∃u v w z,feval E (push z (push w (push v (push u ρ)))) (dand _ _))↔_
  let x:Fin n→A.α:=fun i=>ρ (i.val+4)
  let k:=ρ 1
  let r:=ρ 2
  let s:=ρ 3
  have hterm (u v w z:A.α) (i:Fin n):
      Arithmetic.teval E (push z (push w (push v (push u ρ)))) (.var (i.val+8))=x i:=rfl
  have hx0 (u v w z:A.α) :
      (fun i:Fin (n+2)=>Arithmetic.teval E (push z (push w (push v (push u ρ))))
             (fpush (.var 2) (fpush (.var 3) (fun j:Fin n=>.var (j.val+8))) i))=
         fpush v (fpush u x) := by
    funext i; cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases <;> rfl
  have hxb (u v w z:A.α) :
      (fun i:Fin (n+1)=>Arithmetic.teval E (push z (push w (push v (push u ρ))))
             (fpush (.var 5) (fun j:Fin n=>.var (j.val+8)) i))=
         fpush k x := by
    funext i;cases i using Fin.cases <;> rfl
  have hlocal (u v w z:A.α) :
      feval E (push z (push w (push v (push u ρ)))) (dand (dand
        (dor (dand (.eq (.var 5) .zero) (call A g (.var 1) (fun i=>.var (i.val+8))))
          (dand (.neg (.eq (.var 5) .zero))
            (dand (dand (halfD (.var 5) (.var 3)) (dbeta (.var 6) (.var 7) (.var 3) (.var 2)))
              (dor (dand (drem (.var 5) twoT .zero) (call A h0 (.var 1) (fpush (.var 2) (fpush (.var 3) (fun i=>.var (i.val+8))))))
                  (dand (.neg (drem (.var 5) twoT .zero)) (call A h1 (.var 1) (fpush (.var 2) (fpush (.var 3) (fun i=>.var (i.val+8))))))))))
        (call A b (.var 0) (fpush (.var 5) (fun i=>.var (i.val+8)))))
        (capD (.var 1) (.var 0) (.var 4))) ↔
      (((k=A.zero∧w=g.run x)∨(k≠A.zero∧(u=(Q).half k∧v=beta E r s u)∧
          (((E).rem k (twoA A)=A.zero∧w=h0.run (fpush v (fpush u x)))∨
           ((E).rem k (twoA A)≠A.zero∧w=h1.run (fpush v (fpush u x))))))∧
        z=b.run (fpush k x))∧ρ 0=capRun A w z := by
    simp only [Arithmetic.dand_eval,Arithmetic.dor_eval,call_eval_expanded A P,
      halfD_internal E H Q,Arithmetic.dbeta_eval E H,capD_eval A P,hterm,hx0,hxb]
    have hpar:=Arithmetic.drem_eval E H (push z (push w (push v (push u ρ))))
      (.var 5) twoT .zero (by exact succ_pos A C0 _)
    rw [hpar]
    have hneg : feval E (push z (push w (push v (push u ρ))))
      (.neg (drem (.var 5) twoT .zero)) ↔ ¬ feval E
      (push z (push w (push v (push u ρ)))) (drem (.var 5) twoT .zero) := Iff.rfl
    rw [hneg,hpar]
    -- Rem formula faces reversed equality; all terms are definitional.
    change (((k=A.zero∧w=g.run x)∨(¬k=A.zero∧(u=(Q).half k∧v=beta E r s u)∧
          ((A.zero=(E).rem k (twoA A)∧w=h0.run (fpush v (fpush u x)))∨
           (¬A.zero=(E).rem k (twoA A)∧w=h1.run (fpush v (fpush u x))))))∧
        z=b.run (fpush k x))∧ρ 0=capRun A w z ↔ _
    rw [eq_comm (a:=A.zero) (b:=(E).rem k (twoA A))]
  simp only [hlocal]
  unfold rowRun
  change (∃u v w z,_)↔ρ 0=capRun A
    (if k=A.zero then g.run x else
      if (E).rem k (twoA A)=A.zero then h0.run (fpush (beta E r s ((Q).half k)) (fpush ((Q).half k) x))
      else h1.run (fpush (beta E r s ((Q).half k)) (fpush ((Q).half k) x))) (b.run (fpush k x))
  constructor
  · rintro ⟨u,v,w,z,⟨h,hz⟩,ho⟩
    rw [hz] at ho
    rcases h with ⟨hk,hw⟩|⟨hk,⟨hu,hv⟩,hpar⟩
    · rw [if_pos hk,←hw]; exact ho
    · rw [if_neg hk]
      subst u; subst v
      rcases hpar with ⟨hp,hw⟩|⟨hp,hw⟩
      · rw [if_pos hp,←hw]; exact ho
      · rw [if_neg hp,←hw]; exact ho
  · intro ho
    by_cases hk:k=A.zero
    · refine ⟨A.zero,A.zero,g.run x,b.run (fpush k x),⟨Or.inl ⟨hk,rfl⟩,rfl⟩,?_⟩
      simpa [hk] using ho
    · let u:=(Q).half k
      let v:=beta E r s u
      by_cases hp:(E).rem k (twoA A)=A.zero
      · refine ⟨u,v,h0.run (fpush v (fpush u x)),b.run (fpush k x),
          ⟨Or.inr ⟨hk,⟨rfl,rfl⟩,Or.inl ⟨hp,rfl⟩⟩,rfl⟩,?_⟩
        simpa [hk,hp,u,v] using ho
      · refine ⟨u,v,h1.run (fpush v (fpush u x)),b.run (fpush k x),
          ⟨Or.inr ⟨hk,⟨rfl,rfl⟩,Or.inr ⟨hp,rfl⟩⟩,rfl⟩,?_⟩
        simpa [hk,hp,u,v] using ho

#print axioms rowD_eval
end ATG.PAResearch.L2557
