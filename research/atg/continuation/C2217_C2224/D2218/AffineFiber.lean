import SepCount
namespace D2218
open D2210

-- Exact fiber-count formula after an invertible affine change of
-- separator coordinates into common, row-private, column-private and kernel.
def coordinates {S A B K : Type} (ss : List S) (as : List A) (bs : List B) (ks : List K) :
    List ((S×A×B)×K) :=
  (configurations ss as bs).flatMap (fun t=>ks.map (fun k=>(t,k)))

theorem kernel_count {S A B K : Type} (ss : List S) (as : List A) (bs : List B) (ks : List K)
    (P : S→A→Bool) (Q : S→B→Bool) :
    count (coordinates ss as bs ks)
      (fun tk=>P tk.1.1 tk.1.2.1 && Q tk.1.1 tk.1.2.2) =
      (ss.map (fun s=>count as (P s)*count bs (Q s))).sum * ks.length := by
  unfold coordinates
  have h:=count_product (configurations ss as bs) ks
    (fun t=>P t.1 t.2.1 && Q t.1 t.2.2) (fun _=>true)
  have hlen : count ks (fun _=>true)=ks.length := by
    induction ks <;> simp [count] at *
  simp only [Bool.and_true,hlen] at h
  rw [h,separated_count]

-- Four groups use genuine exhaustive bit-coordinate enumerations;
-- only the shared j coordinates contribute factor width.
theorem binary_affine_fibers (j r c k : Nat)
    (P : List Bool→List Bool→Bool) (Q : List Bool→List Bool→Bool) :
    count (coordinates (binaryWords j) (binaryWords r) (binaryWords c) (binaryWords k))
      (fun tk=>P tk.1.1 tk.1.2.1 && Q tk.1.1 tk.1.2.2) =
      ( (binaryWords j).map
        (fun s=>count (binaryWords r) (P s)*count (binaryWords c) (Q s))).sum * 2^k := by
  rw [kernel_count,binaryWords_length]

-- Coordinate changes preserve *count*, not only existence, as soon as
-- the actual encoder/decoder identities have been certified.
theorem count_coordinate_change {A B : Type} (xs : List A)
    (enc : A→B) (dec : B→A) (h : ∀ a, dec (enc a)=a) (P : A→Bool) :
    count (xs.map enc) (fun b=>P (dec b))=count xs P := by
  rw [count_map]
  simp only [h]

-- A basis change over F2 is implemented by elementary affine reversible
-- steps (swap, shear/XOR, translate); their original coordinate values are
-- not silently discarded. These are exact finite-vector identities.
def shear {n : Nat} (i j : Fin n) (x : Fin n→Bool) : Fin n→Bool :=
  fun a=>if a=i then xor (x i) (x j) else x a

theorem shear_involutive {n : Nat} (i j : Fin n) (hij : i≠j) (x : Fin n→Bool) :
    shear i j (shear i j x)=x := by
  funext a
  by_cases ha:a=i
  · subst a
    unfold shear
    simp only [if_pos rfl,if_neg (Ne.symm hij)]
    cases x i <;> cases x j <;> rfl
  · simp [shear,ha]

def swap {n : Nat} (i j : Fin n) (x : Fin n→Bool) : Fin n→Bool :=
  fun a=>if a=i then x j else if a=j then x i else x a

theorem swap_involutive {n : Nat} (i j : Fin n) (x : Fin n→Bool) :
    swap i j (swap i j x)=x := by
  funext a
  by_cases h:i=j
  · subst j
    by_cases ha:a=i
    · subst a; simp [swap]
    · simp [swap,ha]
  by_cases ha:a=i
  · subst a; simp [swap,Ne.symm h]
  by_cases hb:a=j
  · subst a; simp [swap,Ne.symm h]
  simp [swap,ha,hb]

def translate {n : Nat} (c x : Fin n→Bool) : Fin n→Bool := fun i=>xor (x i) (c i)

theorem translate_involutive {n : Nat} (c x : Fin n→Bool) :
    translate c (translate c x)=x := by
  funext i
  unfold translate
  cases x i <;> cases c i <;> rfl

inductive Op (n : Nat) where
  | xorAt : (i j : Fin n) → i≠j → Op n
  | swapAt : Fin n→Fin n→Op n
  | addConst : (Fin n→Bool) → Op n

def applyOp {n : Nat} : Op n → (Fin n→Bool) → (Fin n→Bool)
  | .xorAt i j _, x => shear i j x
  | .swapAt i j, x => swap i j x
  | .addConst c, x => translate c x

theorem op_involutive {n : Nat} (o : Op n) (x : Fin n→Bool) :
    applyOp o (applyOp o x)=x := by
  cases o with
  | xorAt i j h => exact shear_involutive i j h x
  | swapAt i j => exact swap_involutive i j x
  | addConst c => exact translate_involutive c x

def applyOps {n : Nat} : List (Op n) → (Fin n→Bool) → (Fin n→Bool)
  | [], x => x
  | o::os, x => applyOps os (applyOp o x)

theorem applyOps_append {n : Nat} (as bs : List (Op n)) (x : Fin n→Bool) :
    applyOps (as++bs) x=applyOps bs (applyOps as x) := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => simp [applyOps,ih]

theorem reverse_ops_inverse {n : Nat} (os : List (Op n)) (x : Fin n→Bool) :
    applyOps os.reverse (applyOps os x)=x := by
  induction os generalizing x with
  | nil => rfl
  | cons o os ih =>
    simp only [List.reverse_cons,applyOps,applyOps_append,ih]
    exact op_involutive o x

theorem certified_basis_count {n : Nat} (xs : List (Fin n→Bool)) (os : List (Op n))
    (P : (Fin n→Bool)→Bool) :
    count (xs.map (applyOps os)) (fun y=>P (applyOps os.reverse y))=count xs P :=
  count_coordinate_change xs _ _ (reverse_ops_inverse os) P

-- Kernel multiplication may erase a valuation signal at insufficient
-- precision; choose modulus larger than the genuine scaled bound.
theorem scaled_support (k C M : Nat) (h : 2^k*C<M) :
    (2^k*C)%M≠0 ↔ C≠0 := by
  rw [Nat.mod_eq_of_lt h,Nat.mul_ne_zero_iff]
  simp

#print axioms kernel_count
#print axioms binary_affine_fibers
#print axioms count_coordinate_change
#print axioms shear_involutive
#print axioms swap_involutive
#print axioms translate_involutive
#print axioms op_involutive
#print axioms reverse_ops_inverse
#print axioms certified_basis_count
#print axioms scaled_support
end D2218
