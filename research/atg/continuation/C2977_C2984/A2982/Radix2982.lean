import Online2958
import Mathlib.Logic.Equiv.Fin.Basic
namespace A2982
open PNP.TM PaperI.Native PaperI.ConventionalTrack
open A2958

def digits (b:Nat):(k:Nat)→(Fin k→Fin b) ≃ Fin (b^k)
| 0 => {
    toFun := fun _=>0
    invFun := fun _ i=>Fin.elim0 i
    left_inv := fun _=>funext fun i=>Fin.elim0 i
    right_inv := fun x=>Fin.ext (by change 0=x.val; have hx:x.val<1:=x.isLt;omega) }
| k+1 => {
    toFun := fun f=>finProdFinEquiv (digits b k (fun i=>f i.succ),f 0)
    invFun := fun z=>Fin.cases (finProdFinEquiv.symm z).2
      (digits b k |>.symm (finProdFinEquiv.symm z).1)
    left_inv := by
      intro f
      dsimp only
      rw [Equiv.symm_apply_apply]
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · rfl
      · exact congrFun ((digits b k).symm_apply_apply _) j
    right_inv := by
      intro z
      have h:((digits b k) (fun i=>
          Fin.cases (finProdFinEquiv.symm z).2
            ((digits b k).symm (finProdFinEquiv.symm z).1) i.succ),
          Fin.cases (finProdFinEquiv.symm z).2
            ((digits b k).symm (finProdFinEquiv.symm z).1) 0) =
        finProdFinEquiv.symm z := by
        apply Prod.ext
        · simp
        · rfl
      dsimp only
      rw [h,Equiv.apply_symm_apply] }

def boolFin : Bool ≃ Fin 2 where
  toFun b:=if b then 1 else 0
  invFun i:=i.val==1
  left_inv b:=by cases b <;> rfl
  right_inv i:=by fin_cases i <;> rfl

def carryDigits : Carry ≃ Fin (2^6):=
  (Equiv.arrowCongr (Equiv.refl (Fin 6)) boolFin).trans (digits 2 6)

abbrev Tail := Mem × Carry × Carry × Fin 6 × Fin 4 × Fin 6
abbrev K := 4^6 * (2^6 * (2^6 * (6*(4*6))))

def join {A B:Type}{a b:Nat}(e:A≃Fin a)(f:B≃Fin b):A×B≃Fin (a*b):=
  (Equiv.prodCongr e f).trans finProdFinEquiv

def tailDigits : Tail ≃ Fin K :=
  join (digits 4 6) (join carryDigits (join carryDigits
    (join (Equiv.refl (Fin 6)) (join (Equiv.refl (Fin 4)) (Equiv.refl (Fin 6))))))
def fullDigits (q:Nat):FullState q ≃ Fin ((q+2)*K) :=
  (Equiv.prodCongr (Equiv.refl _) tailDigits).trans finProdFinEquiv

theorem fullDigits_index (q:Nat)(s:Fin (q+2))(a:Tail):
    (fullDigits q (s,a)).val=(tailDigits a).val+K*s.val:=rfl

theorem fullDigits_roundtrip (q:Nat)(s:FullState q):
    (fullDigits q).symm (fullDigits q s)=s:=(fullDigits q).symm_apply_apply s

#print axioms fullDigits_index
#print axioms fullDigits_roundtrip
end A2982
