import PaperII
namespace R2825
open ATG.PaperII
def bits : Nat→List (List Nat)
  | 0 => [[]]
  | n+1 => (bits n).map (0::·) ++ (bits n).map (1::·)
def trits : Nat→List (List Nat)
  | 0 => [[]]
  | n+1 => (trits n).map (0::·) ++ (trits n).map (1::·) ++ (trits n).map (2::·)
theorem bits_count (n : Nat) : (bits n).length=2^n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [bits,ih,Nat.pow_succ,Nat.mul_two]
theorem trits_count (n : Nat) : (trits n).length=3^n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [trits,ih,Nat.pow_succ,Nat.mul_succ,Nat.add_assoc]
theorem bits_complete (xs : List Nat) (h : ∀ x∈xs,x<2) :
    xs∈bits xs.length := by
  induction xs with
  | nil=>simp [bits]
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hr:=ih (fun y hy=>h y (by simp [hy]))
    have hh : x=0 ∨ x=1 := by omega
    rcases hh with rfl|rfl <;> simp [bits,hr]
theorem trits_complete (xs : List Nat) (h : ∀ x∈xs,x<3) :
    xs∈trits xs.length := by
  induction xs with
  | nil=>simp [trits]
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hr:=ih (fun y hy=>h y (by simp [hy]))
    have hh : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases hh with rfl|rfl|rfl <;> simp [trits,hr]
-- Actual affine range maps may repeat outputs. No injectivity premise.
def mixedMenu (r s : Nat) (f : List Nat→List Nat→Word) : List Word :=
  (bits r).flatMap (fun a=>(trits s).map (f a))
theorem mixed_complete (r s : Nat) (f : List Nat→List Nat→Word)
    (a b : List Nat) (ha : a.length=r) (hb : b.length=s)
    (h2 : ∀ x∈a,x<2) (h3 : ∀ x∈b,x<3) :
    f a b∈mixedMenu r s f := by
  have hma:=bits_complete a h2
  have hmb:=trits_complete b h3
  rw [ha] at hma
  rw [hb] at hmb
  apply List.mem_flatMap.mpr
  exact ⟨a,hma,List.mem_map.mpr ⟨b,hmb,rfl⟩⟩
-- Any affine-backdoor/Horn candidate still passes the literal
-- historical whole-formula verifier; failed candidates never claim NO truth.
def select (F : Word) (r s : Nat) (f : List Nat→List Nat→Word) :=
  (mixedMenu r s f).find? (RawParser.verify F)
theorem select_sound {F r s f w} (h : select F r s f=some w) :
    RawParser.verify F w=true := List.find?_some h
theorem select_complete (F : Word) (r s : Nat) (f : List Nat→List Nat→Word)
    (a b : List Nat) (ha : a.length=r) (hb : b.length=s)
    (h2 : ∀ x∈a,x<2) (h3 : ∀ x∈b,x<3)
    (hv : RawParser.verify F (f a b)=true) :
    ∃ w,select F r s f=some w ∧ RawParser.verify F w=true := by
  cases h:select F r s f with
  | some w=>exact ⟨w,rfl,select_sound h⟩
  | none=>
    have hn : ∀ a∈mixedMenu r s f,RawParser.verify F a=false := by
      simpa [select,List.find?_eq_none] using h
    rw [hn _ (mixed_complete r s f a b ha hb h2 h3)] at hv
    contradiction
#print axioms bits_count
#print axioms trits_count
#print axioms bits_complete
#print axioms trits_complete
#print axioms mixed_complete
#print axioms select_sound
#print axioms select_complete
end R2825
