import Conjugate2982
import Compiler2982
namespace A2990
open PNP.TM A2958 A2982

def encode {A B M:Nat}:Fin A ⊕ (Fin B × Fin M)→Fin (total A B M)
| .inl x=>oldIndex x
| .inr (s,j)=>growIndex s j

theorem encode_decode {A B M:Nat}(x:Fin (total A B M))(hm:0<M):
    encode (decode x hm)=x:=by
  unfold decode
  split
  · rfl
  · rename_i h
    apply Fin.ext
    simp [encode,growIndex]
    have h1:=Nat.mod_add_div (x.val-A) M
    rw [Nat.mul_comm] at h1
    omega

def blockEquiv (A B M:Nat)(hm:0<M):Fin (total A B M)≃Fin A ⊕ (Fin B×Fin M) where
  toFun x:=decode x hm
  invFun:=encode
  left_inv x:=encode_decode x hm
  right_inv x:=by cases x with
    | inl q=>exact decode_old hm q
    | inr q=>obtain ⟨s,j⟩:=q;exact decode_grow hm s j

def sumMap {A A' B M:Nat}(e:Fin A≃Fin A'):
    (Fin A ⊕ (Fin B×Fin M))≃(Fin A' ⊕ (Fin B×Fin M)) :=
  Equiv.sumCongr e (Equiv.refl _)

def dispatchEquiv {A A' B M:Nat}(e:Fin A≃Fin A')(hm:0<M):
    Fin (total A B M)≃Fin (total A' B M):=
  (blockEquiv A B M hm).trans ((sumMap e).trans (blockEquiv A' B M hm).symm)

theorem dispatch_old {A A' B M:Nat}(e:Fin A≃Fin A')(hm:0<M)(x:Fin A):
    dispatchEquiv (B:=B) e hm (oldIndex (M:=M) x)=oldIndex (e x):=by
  change encode ((sumMap e) (decode (oldIndex x) hm))=_
  rw [decode_old];rfl

theorem dispatch_grow {A A' B M:Nat}(e:Fin A≃Fin A')(hm:0<M)(s:Fin B)(j:Fin M):
    dispatchEquiv e hm (growIndex (A:=A) s j)=growIndex (A:=A') s j:=by
  change encode ((sumMap e) (decode (growIndex s j) hm))=_
  rw [decode_grow];rfl

theorem map_old {A A' B M:Nat}(e:Fin A≃Fin A')(hm:0<M)(r:Transition A):
    mapRow (dispatchEquiv (B:=B) e hm) (liftOld (M:=M) r)=
      liftOld (mapRow e r):=by
  cases r with
  | mk st w d=>cases st <;> simp [mapRow,mapState,liftOld,Subroutine.mapState,dispatch_old]

theorem map_grow {A A' B M:Nat}(e:Fin A≃Fin A')(hm:0<M)(ready:Fin B→Fin A)(s:Fin B)(r:Transition M):
    mapRow (dispatchEquiv e hm) (liftGrow ready s r)=liftGrow (fun q=>e (ready q)) s r:=by
  cases r with
  | mk st w d=>
    cases st with
    | running q=>simp [mapRow,mapState,liftGrow,Subroutine.mapState,dispatch_grow]
    | halted h=>cases h <;> simp [mapRow,mapState,liftGrow,Subroutine.mapState,combineResume,dispatch_old]

theorem tmEq {n:Nat}(a b:TM n)(h1:a.transition=b.transition)(h2:a.start=b.start):a=b:=by
  cases a;cases b;cases h1;cases h2;rfl

theorem combine_conjugate {A A' B M:Nat}(e:Fin A≃Fin A')(O:TM A)(G:TM M)
    (exit:Fin A→Option (Fin B))(ready:Fin B→Fin A):
    let hm:=Nat.zero_lt_of_lt G.start.isLt
    combine (relabel e O) G (fun q=>exit (e.symm q)) (fun s=>e (ready s))=
      relabel (dispatchEquiv e hm) (combine O G exit ready):=by
  dsimp only
  let hm:=Nat.zero_lt_of_lt G.start.isLt
  let ee:=dispatchEquiv (B:=B) e hm
  change combine (relabel e O) G (fun q=>exit (e.symm q)) (fun s=>e (ready s))=relabel ee (combine O G exit ready)
  apply tmEq
  · funext q a
    let x:=ee.symm q
    have hq:q=ee x:=(ee.apply_symm_apply q).symm
    rw [hq,transition_exact]
    have hx:encode (decode x hm)=x:=encode_decode x hm
    generalize hz:decode x hm=z
    rw [hz] at hx
    cases z with
    | inl i=>
      change oldIndex i=x at hx
      rw [←hx,show ee (oldIndex i)=oldIndex (B:=B) (M:=M) (e i) from dispatch_old e hm i]
      cases he:exit i with
      | none=>
        rw [combine_old _ _ _ _ _ _ (by simpa using he),combine_old _ _ _ _ _ _ he,transition_exact,map_old]
      | some s=>
        rw [combine_enter _ _ _ _ _ _ _ (by simpa using he),combine_enter _ _ _ _ _ _ _ he]
        simp [mapRow,mapState]
        exact (dispatch_grow e hm s G.start).symm
    | inr pair=>
      obtain ⟨s,j⟩:=pair
      change growIndex s j=x at hx
      rw [←hx,show ee (growIndex s j)=growIndex (A:=A') s j from dispatch_grow e hm s j]
      rw [combine_growth,combine_growth,map_grow]
  · change oldIndex (e O.start) = ee (oldIndex O.start)
    exact (dispatch_old e hm O.start).symm

#print axioms encode_decode
#print axioms dispatch_old
#print axioms dispatch_grow
#print axioms map_old
#print axioms map_grow
#print axioms combine_conjugate
end A2990
