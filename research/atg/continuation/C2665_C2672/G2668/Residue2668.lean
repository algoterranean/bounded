import Std
namespace ATG.G2668
theorem inverse_lift (D l : Nat) (hd:D%2=1) :
    ∃ a q,D*a=1+2^l*q := by
  induction l with
  | zero =>
    refine ⟨1,D-1,?_⟩
    simp;omega
  | succ l ih =>
    obtain ⟨a,q,he⟩:=ih
    by_cases hq:q%2=0
    · refine ⟨a,q/2,?_⟩
      have h:q=2*(q/2):=by have :=Nat.mod_add_div q 2;omega
      calc
        D*a=1+2^l*q:=he
        _=1+2^(l+1)*(q/2):=by
          rw [Nat.pow_succ, Nat.mul_assoc (2^l) 2 (q/2),←h]
    · refine ⟨a+2^l,(q+D)/2,?_⟩
      have h:(q+D)=2*((q+D)/2):=by
        have h1:=Nat.mod_add_div q 2
        have h2:=Nat.mod_add_div D 2
        have h3:=Nat.mod_add_div (q+D) 2
        have h4:=(Nat.mod_lt q (by decide:0<2))
        omega
      calc
        D*(a+2^l)=D*a+D*2^l:=by rw [Nat.mul_add]
        _=1+2^l*(q+D):=by rw [he,Nat.mul_add,Nat.mul_comm D (2^l)];omega
        _=1+2^(l+1)*((q+D)/2):=by
          rw [Nat.pow_succ,Nat.mul_assoc (2^l) 2 ((q+D)/2),←h]

theorem inverse_exists (D l : Nat) (hd:D%2=1) :
    ∃ a,(D*a)%2^l=1%2^l := by
  obtain ⟨a,q,h⟩:=inverse_lift D l hd
  exact ⟨a,by rw [h,Nat.add_mul_mod_self_left]⟩

theorem sub_residue (v K J M : Nat) (eq:v+K=J) (hm:0<M) :
    v%M=(J%M+M-K%M)%M := by
  have hv:=Nat.mod_lt v hm
  have hk:=Nat.mod_lt K hm
  have hj:=Nat.mod_lt J hm
  have he:=congrArg (fun n:Nat=>n%M) eq
  change (v+K)%M=J%M at he
  rw [Nat.add_mod] at he
  by_cases h:v%M+K%M<M
  · rw [Nat.mod_eq_of_lt h] at he
    have hJ:J%M+M-K%M=v%M+M:=by omega
    rw [hJ,Nat.add_mod_right,Nat.mod_mod]
  · rw [Nat.mod_eq_sub_mod (by omega : v%M+K%M≥M),
        Nat.mod_eq_of_lt (by omega : v%M+K%M-M<M)] at he
    have heq:J%M+M-K%M=v%M:=by omega
    rw [heq,Nat.mod_mod]

theorem recover_residue (D M out J K a:Nat)
    (eq:D*out+K=J) (hM:0<M) (inv:(D*a)%M=1%M) :
    out%M=(a*((J%M+M-K%M)%M))%M := by
  have h:=sub_residue (D*out) K J M eq hM
  rw [←h,Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mul_comm a D,
    ←Nat.mod_mul_mod,inv,Nat.mod_mul_mod,Nat.one_mul]

#print axioms inverse_lift
#print axioms inverse_exists
#print axioms sub_residue
#print axioms recover_residue
end ATG.G2668
