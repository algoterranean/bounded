import GrammarVPVLanguage

/-! Exact CN Definition 8.2 universal base matrices, with all
number/string sorts enforced and actual standard operations. -/
namespace ATG.GrammarVPVBase
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes ATG.GrammarVPVLanguage
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section

def characteristic {k : Nat} {arg : Fin k→Ty} (p : Env arg→Prop) : Op k arg Ty.num where
  run x := @decide (p x) (Classical.propDecidable _) |> bnum
  exponent := 1
  bound x := by
    change bnum _ ≤ (2+∑ j,size (arg j) (x j))^1
    exact (bnum_le _).trans (by simp; omega)

theorem characteristic_one {k : Nat} {arg : Fin k→Ty} (p : Env arg→Prop) (x : Env arg) :
    (characteristic p).run x=(1:Nat) ↔ p x := by
  classical
  change bnum (decide (p x))=1 ↔ p x
  by_cases h:p x <;> simp [h,bnum]

abbrev NN : Fin 2→Ty := fun _=>Ty.num
abbrev NS : Fin 2→Ty := Fin.cases Ty.num (fun _ : Fin 1=>Ty.str)
def addOp : Op 2 NN Ty.num := badd (bvar 0) (bvar 1)
def mulOp : Op 2 NN Ty.num := bmul (bvar 0) (bvar 1)
def lengthOp : Op 1 (fun _=>Ty.str) Ty.num := bvar 0
def leOp : Op 2 NN Ty.num := characteristic fun x=> (x 0 : Nat)≤x 1
def bitOp : Op 2 NS Ty.num := characteristic fun x=>rawBit (x 0) (x 1).val

def zeroT {k : Nat} {ctx : Fin k→Ty} : Term ctx Ty.num := .app (bconst 0 0 (fun _=>Ty.num)) Fin.elim0
def plus {k : Nat} {ctx : Fin k→Ty} (a b : Term ctx Ty.num) : Term ctx Ty.num := .app addOp ![a,b]
def times {k : Nat} {ctx : Fin k→Ty} (a b : Term ctx Ty.num) : Term ctx Ty.num := .app mulOp ![a,b]
def lenT {k : Nat} {ctx : Fin k→Ty} (a : Term ctx Ty.str) : Term ctx Ty.num := .app lengthOp ![a]
def pdT {k : Nat} {ctx : Fin k→Ty} (a : Term ctx Ty.num) : Term ctx Ty.num := .app pd ![a]
def fSET {k : Nat} {ctx : Fin k→Ty} (a b : Term ctx Ty.str) : Term ctx Ty.num := .app fSE ![a,b]
def leM {k : Nat} {ctx : Fin k→Ty} (a b : Term ctx Ty.num) : Matrix ctx :=
  .equal (.app leOp ![a,b]) oneT
def ltM {k : Nat} {ctx : Fin k→Ty} (a b : Term ctx Ty.num) : Matrix ctx :=
  Matrix.conj (leM a b) (Matrix.neg (.equal a b))
def bitM {k : Nat} {ctx : Fin k→Ty} (a : Term ctx Ty.num) (b : Term ctx Ty.str) : Matrix ctx :=
  .equal (.app bitOp (fun j=>Fin.cases (motive:=fun j=>Term ctx (NS j)) a (fun _=>b) j)) oneT

theorem eval_le {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (a b : Term ctx Ty.num) :
    satisfies x (leM a b) ↔ (eval x a : Nat)≤eval x b :=
  characteristic_one _ _

theorem eval_lt {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (a b : Term ctx Ty.num) :
    satisfies x (ltM a b) ↔ (eval x a : Nat)<eval x b := by
  rw [ltM,eval_conj,eval_le]
  exact Nat.lt_iff_le_and_ne.symm

theorem eval_bit {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (a : Term ctx Ty.num) (b : Term ctx Ty.str) :
    satisfies x (bitM a b) ↔ rawBit (eval x a) (eval x b).val :=
  characteristic_one _ _

abbrev Ctx : Fin 4→Ty := ![Ty.num,Ty.num,Ty.str,Ty.str]
def x : Term Ctx Ty.num := .var 0
def y : Term Ctx Ty.num := .var 1
def X : Term Ctx Ty.str := .var 2
def Y : Term Ctx Ty.str := .var 3
def succT {k : Nat} {ctx : Fin k→Ty} (a : Term ctx Ty.num) := plus a oneT

def B1 : Matrix Ctx := Matrix.neg (.equal (succT x) zeroT)
def B2 : Matrix Ctx := .impl (.equal (succT x) (succT y)) (.equal x y)
def B3 : Matrix Ctx := .equal (plus x zeroT) x
def B4 : Matrix Ctx := .equal (plus x (succT y)) (succT (plus x y))
def B5 : Matrix Ctx := .equal (times x zeroT) zeroT
def B6 : Matrix Ctx := .equal (times x (succT y)) (plus (times x y) x)
def B7 : Matrix Ctx := .impl (Matrix.conj (leM x y) (leM y x)) (.equal x y)
def B8 : Matrix Ctx := leM x (plus x y)
def B9 : Matrix Ctx := leM zeroT x
def B10 : Matrix Ctx := Matrix.disj (leM x y) (leM y x)
def B11 : Matrix Ctx := Matrix.iff (leM x y) (ltM x (succT y))
def B12a : Matrix Ctx := .equal (pdT zeroT) zeroT
def B12b : Matrix Ctx := .impl (Matrix.neg (.equal x zeroT)) (.equal (succT (pdT x)) x)
def L1 : Matrix Ctx := .impl (bitM x X) (ltM x (lenT X))
def L2 : Matrix Ctx := .impl (.equal (succT x) (lenT X)) (bitM x X)
def FSE : Matrix Ctx :=
  Matrix.conj (leM (fSET X Y) (lenT X))
    (Matrix.conj (.impl (ltM (fSET X Y) (lenT X)) (Matrix.neg (Matrix.iff (bitM (fSET X Y) X) (bitM (fSET X Y) Y))))
      (.impl (ltM x (fSET X Y)) (Matrix.iff (bitM x X) (bitM x Y))))
def SE : Matrix Ctx := .impl (Matrix.conj (.equal (lenT X) (lenT Y)) (.equal (fSET X Y) (lenT X))) (.equal X Y)

def basic : List (Matrix Ctx) :=
  [B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12a,B12b,L1,L2,FSE,SE]

theorem basic_std (p : Matrix Ctx) (hp : p∈basic) (v : Env Ctx) : satisfies v p := by
  simp only [basic,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change ¬(show Nat from v 0)+1=0; omega
  · change (show Nat from v 0)+1=(show Nat from v 1)+1→(show Nat from v 0)=(show Nat from v 1); omega
  · rfl
  · rfl
  · rfl
  · rfl
  · change satisfies v (Matrix.conj (leM x y) (leM y x))→_
    rw [eval_conj,eval_le,eval_le]
    exact fun h=>Nat.le_antisymm h.1 h.2
  · rw [B8,eval_le]; exact Nat.le_add_right _ _
  · rw [B9,eval_le]; exact Nat.zero_le _
  · rw [B10,eval_disj,eval_le,eval_le]; exact Nat.le_total _ _
  · rw [B11,eval_iff,eval_le,eval_lt]
    change ((show Nat from v 0)≤(show Nat from v 1)) ↔ (show Nat from v 0)<(show Nat from v 1)+1
    omega
  · rfl
  · change (show Nat from v 0)≠0→(show Nat from v 0)-1+1=(show Nat from v 0); omega
  · change satisfies v (bitM x X)→satisfies v (ltM x (lenT X))
    rw [eval_bit,eval_lt]
    exact rawBit_lt
  · change (show Nat from v 0)+1=(v 2).val.length→satisfies v (bitM x X)
    rw [eval_bit]
    intro h
    have hn : (v 2).val≠[] := by intro he; simp [he] at h
    have hh := last_bit_of_canon (v 2).val (v 2).property hn
    change rawBit (v 0) (v 2).val
    have he : (v 2).val.length-1=(show Nat from v 0) := by omega
    rwa [he] at hh
  · unfold FSE
    rw [eval_conj,eval_le,eval_conj]
    simp only [satisfies,Matrix.neg]
    -- Use the actual fSE defining axiom, evaluating the nested atoms explicitly.
    refine ⟨?_,?_,?_⟩
    · exact (eq540 (v 2) (v 3) (v 0)).1
    · rw [eval_lt,eval_iff,eval_bit,eval_bit]
      exact (eq540 (v 2) (v 3) (v 0)).2.1
    · rw [eval_lt,eval_iff,eval_bit,eval_bit]
      exact (eq540 (v 2) (v 3) (v 0)).2.2
  · change satisfies v (Matrix.conj (.equal (lenT X) (lenT Y)) (.equal (fSET X Y) (lenT X)))→_
    rw [eval_conj]
    exact fun h=>eq541 (v 2) (v 3) h.1 h.2

theorem basic_cut (p : Matrix Ctx) (hp : p∈basic) (v : (j : Fin 4)→CutCar (Ctx j)) :
    csatisfies v p := universal_transfer p (basic_std p hp) v

#print axioms characteristic_one
#print axioms eval_le
#print axioms eval_lt
#print axioms eval_bit
#print axioms basic_std
#print axioms basic_cut
end
end ATG.GrammarVPVBase
