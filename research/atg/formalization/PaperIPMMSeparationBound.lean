import PaperIPMMSeparatedGraphs

/-! Safe quantitative lower bound for the actual encoding fraction,
sharper than the manuscript's e^-1 bound at the same component scale.
The total prescribed vertex occurrences equal edges + components when
the data are nonempty disjoint contiguous partial paths. This latter
combinatorial identity is supplied explicitly as `hbudget` below. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- Elementary integer loss bound for distinct labels, avoiding real
floating point approximations or uncharged asymptotic constants. -/
theorem desc_loss (l p : Nat) (hp : p≤l) : l^p≤l.descFactorial p+p*p*l^(p-1) := by
  induction p with
  | zero=>simp
  | succ p ih=>
    cases p with
    | zero=>simp
    | succ p=>
      let m:=p+1
      have hm : m≤l := by dsimp [m];omega
      have h1:=Nat.mul_le_mul_left l (ih hm)
      have h2:=Nat.mul_le_mul_left m (Nat.descFactorial_le_pow l m)
      have h3 : l=(l-m)+m := by omega
      have h4 : l*(l.descFactorial m)=(l-m)*(l.descFactorial m)+m*(l.descFactorial m) := by
        calc
          l*l.descFactorial m=((l-m)+m)*l.descFactorial m := congrArg (fun x=>x*l.descFactorial m) h3
          _=_ := by rw [Nat.add_mul]
      have h5 : l*(m*m*l^(m-1))=m*m*l^m := by
        have he : l^m=l^(m-1)*l := by rw [←pow_succ]; congr 1 <;> dsimp [m] <;> omega
        rw [he]
        ring
      change l^(m+1)≤l.descFactorial (m+1)+(m+1)*(m+1)*l^m
      rw [pow_succ,Nat.descFactorial_succ]
      rw [Nat.mul_comm (l^m) l]
      change l*l^m≤(l-m)*l.descFactorial m+(m+1)*(m+1)*l^m
      have hi0 : l*l^m≤l*(l.descFactorial m+m*m*l^(m-1)) := h1
      rw [Nat.mul_add,h4,h5] at hi0
      have hb : m*l^m+m*m*l^m≤(m+1)*(m+1)*l^m := by
        rw [←Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      omega

theorem half_desc (l p : Nat) (hp:p≤l) (hroom:2*p*p≤l) : l^p≤2*l.descFactorial p := by
  cases p with
  | zero=>simp
  | succ p=>
    have h:=desc_loss l (p+1) hp
    have hm:=Nat.mul_le_mul_right (l^p) hroom
    have he : l^(p+1)=l*l^p := pow_succ' l p
    rw [←he] at hm
    simp only [Nat.add_sub_cancel] at h
    have hm' : 2*((p+1)*(p+1)*l^p)≤l^(p+1) := by simpa [Nat.mul_assoc] using hm
    omega

theorem factorial_layer_bound (l m : Nat) (hm:m≤l) : l.factorial≤l^m*(l-m).factorial := by
  have h:=Nat.mul_le_mul_right (l-m).factorial (Nat.descFactorial_le_pow l m)
  rwa [Nat.mul_comm (l.descFactorial m),Nat.factorial_mul_descFactorial hm] at h

variable {l p k : Nat}

def vertexMass (C : ComponentData l p k) : Nat := ∑ j : Layer k,(C.occupied j).card

theorem layer_count_bound (C : ComponentData l p k) (hp:p≤l) :
    Fintype.card (Frames l k)≤l^(vertexMass C)*∏ j : Layer k,(l-(C.occupied j).card).factorial := by
  rw [frames_count,vertexMass,←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  have he : l.factorial^(k+1)=∏ _j : Layer k,l.factorial := by simp
  rw [he]
  apply Finset.prod_le_prod'
  intro j hj
  have hc:(C.occupied j).card≤p := by
    have h:=Finset.card_le_univ (C.occupied j)
    simpa using h
  exact factorial_layer_bound l _ (hc.trans hp)

/-- On genuine full permutation graphs, at least 1/(2*l^e) of all
completions put prescribed components on distinct full paths whenever
vertex mass ≤ e+p and 2p²≤l. No counting of independent edge trials. -/
theorem separation_probability_lower (C : ComponentData l p k) (e : Nat)
    (hl:0<l) (hp:p≤l) (hroom:2*p*p≤l) (hbudget:vertexMass C≤e+p) :
    Fintype.card (Graph l k)≤2*l^e*Fintype.card (NormalSeparated C) := by
  let F:=∏ j : Layer k,(l-(C.occupied j).card).factorial
  have h1 := layer_count_bound C hp
  have h2 : l^(vertexMass C)≤l^(e+p) := Nat.pow_le_pow_right hl hbudget
  have h3 := Nat.mul_le_mul_right F (half_desc l p hp hroom)
  have h4 : l^(e+p)*F≤2*l^e*(l.descFactorial p*F) := by
    rw [pow_add]
    have hh := Nat.mul_le_mul_left (l^e) h3
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh
  have h5 := h1.trans ((Nat.mul_le_mul_right F h2).trans h4)
  rw [←separated_frame_count C,←Fintype.card_congr (separatedGraphEquiv C),Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,frames_count,pow_succ] at h5
  rw [graph_count]
  have h6 : l.factorial^k*l.factorial≤(2*l^e*Fintype.card (NormalSeparated C))*l.factorial := by
    convert h5 using 1 <;> ring
  exact Nat.le_of_mul_le_mul_right h6 (Nat.factorial_pos l)

#print axioms desc_loss
#print axioms half_desc
#print axioms factorial_layer_bound
#print axioms layer_count_bound
#print axioms separation_probability_lower
end
end PaperI.PMM
