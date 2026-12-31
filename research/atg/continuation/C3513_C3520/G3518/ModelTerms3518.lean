import CapSelect3518
namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarBits
noncomputable section
set_option maxHeartbeats 2000000

theorem value_zero (P:Structure){n:Nat}(x:Env P n):value P (z:Term n) x=smallZero P:=by
  change P.func .zero (fun j=>value P (Fin.elim0 j) x)=smallZero P
  have h:(fun j=>value P (Fin.elim0 j) x)=(Fin.elim0:Fin 0→P.Carrier):=by funext j;exact Fin.elim0 j
  rw [h];rfl

theorem value_one (P:Structure){n:Nat}(x:Env P n):value P (one:Term n) x=smallOne P:=by
  change P.func .succ (fun _=>value P (z:Term n) x)=smallOne P
  rw [value_zero];rfl

theorem value_vec2 (P:Structure){n:Nat}(a b:Term n)(x:Env P n):
    (fun j=>value P (![a,b] j) x)=![value P a x,value P b x]:=by
  funext j;cases j using Fin.cases
  · rfl
  · rename_i j;rw [Fin.eq_zero j];rfl

theorem value_vec3 (P:Structure){n:Nat}(a b c:Term n)(x:Env P n):
    (fun j=>value P (![a,b,c] j) x)=![value P a x,value P b x,value P c x]:=by
  funext j;fin_cases j <;> rfl

theorem value_vec4 (P:Structure){n:Nat}(a b c d:Term n)(x:Env P n):
    (fun j=>value P (![a,b,c,d] j) x)=![value P a x,value P b x,value P c x,value P d x]:=by
  funext j;fin_cases j <;> rfl

theorem value_add (P:Structure){n:Nat}(a b:Term n)(x:Env P n):
    value P (add a b) x=plus P (value P a x) (value P b x):=by
  change P.func .add (fun j=>value P (![a,b] j) x)=_
  rw [value_vec2];rfl

theorem value_mul (P:Structure){n:Nat}(a b:Term n)(x:Env P n):
    value P (mul a b) x=times P (value P a x) (value P b x):=by
  change P.func .mul (fun j=>value P (![a,b] j) x)=_
  rw [value_vec2];rfl

theorem value_len (P:Structure){n:Nat}(a:Term n)(x:Env P n):
    value P (len a) x=L P (value P a x):=rfl

theorem value_bit (P:Structure){n:Nat}(a b:Term n)(x:Env P n):
    value P (.app bitCode ![a,b]) x=P.func bitCode ![value P a x,value P b x]:=by
  change P.func bitCode (fun j=>value P (![a,b] j) x)=_
  rw [value_vec2]

theorem args3_eta {α:Type}(x:Fin 3→α):x=![x 0,x 1,x 2]:=by funext j;fin_cases j <;> rfl
theorem args4_eta {α:Type}(x:Fin 4→α):x=![x 0,x 1,x 2,x 3]:=by funext j;fin_cases j <;> rfl
theorem args5_eta {α:Type}(x:Fin 5→α):x=![x 0,x 1,x 2,x 3,x 4]:=by funext j;fin_cases j <;> rfl

#print axioms value_zero
#print axioms value_one
#print axioms value_add
#print axioms value_mul
#print axioms value_len
#print axioms value_bit
end
end G3510
