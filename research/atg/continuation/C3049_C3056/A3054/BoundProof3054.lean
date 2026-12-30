import BinaryPVProof
namespace A3054
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVBaseAxioms ATG.BinaryPVProof
noncomputable section
set_option maxHeartbeats 1500000

def app1 {n:Nat}(c:Code 1)(t:Term n):Term n:=.app c (fun _=>t)
def pred {n:Nat}(c:Code 1)(t:Term n):Form n:=.eq (app1 c t) one
def halt (H:Code 1):Form 0:=.some (pred H (.var 0))
def ax1 (A H T:Code 1):Form 0:=
  .all (.imp (pred A (.var 0)) (.or (.le (.var 0) one) (pred H (app1 T (.var 0)))))
def ax2 (A H B:Code 1):Form 0:=
  .all (.all (.imp (pred H (.var 1)) (.imp (pred A (.var 0)) (.le (.var 0) (app1 B (.var 1))))))
def target (A:Code 1):Form 0:=
  .some (.all (.imp (pred A (.var 0)) (.le (.var 0) (.var 1))))

theorem emD {n:Nat}(Γ:List (Form n))(p:Form n):Derives Γ (.or p (.not p)):=by
  apply Derives.dne
  apply Derives.notI
  let G:List (Form n):=.not (.or p (.not p))::Γ
  have hnot:Derives G (.not (.or p (.not p))):=Derives.hyp (by simp [G])
  have hn:Derives G (.not p):=by
    apply Derives.notI
    have hp : Derives (p::G) p:=Derives.hyp (by simp)
    have hnp : Derives (p::G) (.not (.or p (.not p))):=Derives.hyp (by simp [G])
    exact Derives.notE hnp (Derives.orL hp)
  exact Derives.notE hnot (Derives.orR hn)

/-- Exact literal model-semantic consequence of the two actual universally
    closed open row identities. This is classical even in an arbitrary
    nonstandard structure, and does not use model induction. -/
theorem finite_row_holds (M:Structure)(A H T B:Code 1)
    (h1:Holds M Fin.elim0 (ax1 A H T))(h2:Holds M Fin.elim0 (ax2 A H B)):
    Holds M Fin.elim0 (target A):=by
  classical
  let x0:Env M 0:=Fin.elim0
  let top:=value M (one:Term 0) x0
  have one_independent {n:Nat}(v:Env M n):value M (one:Term n) v=top:=by
    unfold top one succ z
    change M.func Code.succ _=M.func Code.succ _
    congr 1
    funext j
    change M.func Code.zero _=M.func Code.zero _
    congr 1
    funext k
    exact Fin.elim0 k
  let a:=fun x:M.Carrier=>M.func A (fun _=>x)=top
  let h:=fun x:M.Carrier=>M.func H (fun _=>x)=top
  let t:=fun x:M.Carrier=>M.func T (fun _=>x)
  let b:=fun x:M.Carrier=>M.func B (fun _=>x)
  have h1' :∀ x,a x→M.le x top∨h (t x):=by
    intro x
    have hh:=h1 x
    change (M.func A (fun _=>x)=value M one (extend x x0)) →
      (M.le x (value M one (extend x x0))∨M.func H (fun _=>t x)=value M one (extend x x0)) at hh
    rw [one_independent] at hh
    exact hh
  have h2':∀ y x,h y→a x→M.le x (b y):=by
    intro y x
    have hh:=h2 y x
    change (M.func H (fun _=>y)=value M one (extend x (extend y x0))) →
      (M.func A (fun _=>x)=value M one (extend x (extend y x0)))→M.le x (b y) at hh
    rw [one_independent] at hh
    exact hh
  have out:∃ y,∀ x,a x→M.le x y:=by
    by_cases he:∃ y,h y
    · obtain ⟨y,hy⟩:=he
      exact ⟨b y,fun x=>h2' y x hy⟩
    · exact ⟨top,fun x hx=>(h1' x hx).elim id (fun hh=>False.elim (he ⟨t x,hh⟩))⟩
  obtain ⟨y,hy⟩:=out
  refine ⟨y,?_⟩
  intro x
  change (M.func A (fun _=>x)=value M one (extend x (extend y x0)))→M.le x y
  rw [one_independent]
  exact hy x

#print axioms emD
#print axioms finite_row_holds
end
end A3054
