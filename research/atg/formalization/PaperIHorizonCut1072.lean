import NonstandardStrings
import BinaryPVCut

/-! Actual arithmetic-length initial cuts at arbitrary nonstandard positive
coordinates. Both carriers are subtypes of the existing free-ultrafilter
quotients, not a new syntactic or missing-history model. -/
namespace ATG.PaperIHorizonCut1072
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 1000000

structure Base where
  seq : Nat→Nat
  large : ∀ k:Nat, ∀ᶠ i in (U:Filter Nat), k<seq i

def At (b:Base)(x:M):Prop := ∃ k:Nat, leM x (ofSeq fun i=>(b.seq i)^k)
abbrev Num (b:Base) := {x:M // At b x}
abbrev Word (b:Base) := {w:S // At b (Len w)}

def RN (b:Base)(f:Nat→Nat):Prop := At b (ofSeq f)
def RW (b:Base)(f:Nat→List Bool):Prop := At b (Len (ofStrings f))

theorem rn_iff (b:Base)(f:Nat→Nat):RN b f ↔ ∃ k,∀ᶠ i in (U:Filter Nat), f i≤(b.seq i)^k := by
  unfold RN At; simp only [leM_seq]
theorem rw_iff (b:Base)(f:Nat→List Bool):RW b f ↔ ∃ k,∀ᶠ i in (U:Filter Nat), (f i).length≤(b.seq i)^k :=
  rn_iff b _

theorem rn_mono {b:Base}{f g:Nat→Nat}(hg:RN b g)(h:∀ᶠ i in (U:Filter Nat),f i≤g i):RN b f := by
  obtain ⟨k,hk⟩ := (rn_iff b g).mp hg
  exact (rn_iff b f).mpr ⟨k,(h.and hk).mono fun i hi=>hi.1.trans hi.2⟩

theorem rn_const (b:Base)(n:Nat):RN b (fun _=>n) :=
  (rn_iff b _).mpr ⟨1,(b.large n).mono fun i hi=>by simpa using Nat.le_of_lt hi⟩
theorem rn_base (b:Base):RN b b.seq := (rn_iff b _).mpr ⟨1,Filter.Eventually.of_forall fun _=>by simp⟩

theorem rn_add {b:Base}{f g:Nat→Nat}(hf:RN b f)(hg:RN b g):RN b (fun i=>f i+g i) := by
  obtain ⟨r,hr⟩:=(rn_iff b f).mp hf
  obtain ⟨s,hs⟩:=(rn_iff b g).mp hg
  apply (rn_iff b _).mpr
  refine ⟨max r s+1,?_⟩
  exact ((hr.and hs).and (b.large 1)).mono fun i h=>by
    have h1 := Nat.pow_le_pow_right (show 0<b.seq i by omega) (Nat.le_max_left r s)
    have h2 := Nat.pow_le_pow_right (show 0<b.seq i by omega) (Nat.le_max_right r s)
    rw [Nat.pow_succ]
    calc
      f i+g i ≤ (b.seq i)^(max r s)+(b.seq i)^(max r s) := Nat.add_le_add (h.1.1.trans h1) (h.1.2.trans h2)
      _ = (b.seq i)^(max r s)*2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem rn_mul {b:Base}{f g:Nat→Nat}(hf:RN b f)(hg:RN b g):RN b (fun i=>f i*g i) := by
  obtain ⟨r,hr⟩:=(rn_iff b f).mp hf
  obtain ⟨s,hs⟩:=(rn_iff b g).mp hg
  refine (rn_iff b _).mpr ⟨r+s,?_⟩
  exact (hr.and hs).mono fun i h=>by rw [Nat.pow_add];exact Nat.mul_le_mul h.1 h.2

theorem rn_pow {b:Base}{f:Nat→Nat}(hf:RN b f)(k:Nat):RN b (fun i=>(f i)^k) := by
  induction k with
  | zero=>simpa using rn_const b 1
  | succ k ih=>simpa only [Nat.pow_succ] using rn_mul ih hf

def mkNum {b:Base}(f:Nat→Nat)(hf:RN b f):Num b:=⟨ofSeq f,hf⟩
def mkWord {b:Base}(f:Nat→List Bool)(hf:RW b f):Word b:=⟨ofStrings f,hf⟩
def nr {b:Base}(a:Num b):Nat→Nat := Classical.choose (exists_seq a.val)
def wr {b:Base}(a:Word b):Nat→List Bool := Classical.choose (Quotient.exists_rep a.val)

theorem nr_exact {b:Base}(a:Num b):ofSeq (nr a)=a.val:=Classical.choose_spec (exists_seq a.val)
theorem wr_exact {b:Base}(a:Word b):ofStrings (wr a)=a.val:=Classical.choose_spec (Quotient.exists_rep a.val)

theorem nr_ret {b:Base}(a:Num b):RN b (nr a) := by unfold RN;rw [nr_exact];exact a.property
theorem wr_ret {b:Base}(a:Word b):RW b (wr a) := by unfold RW;rw [wr_exact];exact a.property

theorem nr_mk {b:Base}(f:Nat→Nat)(hf:RN b f):∀ᶠ i in (U:Filter Nat),nr (mkNum f hf) i=f i :=
  Quotient.exact (nr_exact (mkNum f hf))
theorem wr_mk {b:Base}(f:Nat→List Bool)(hf:RW b f):∀ᶠ i in (U:Filter Nat),wr (mkWord f hf) i=f i :=
  Quotient.exact (wr_exact (mkWord f hf))

theorem at_initial {b:Base}{x y:M}(hy:At b y)(h:leM x y):At b x := by
  obtain ⟨f,rfl⟩:=exists_seq x
  obtain ⟨g,rfl⟩:=exists_seq y
  exact rn_mono hy ((leM_seq _ _).mp h)

def model (b:Base):ATG.TwoSorted.Model where
  Num:=Num b
  Str:=Word b
  zero:=mkNum (fun _=>0) (rn_const b 0)
  one:=mkNum (fun _=>1) (rn_const b 1)
  add:=fun a c=>mkNum (fun i=>nr a i+nr c i) (rn_add (nr_ret a) (nr_ret c))
  mul:=fun a c=>mkNum (fun i=>nr a i*nr c i) (rn_mul (nr_ret a) (nr_ret c))
  length:=fun w=>⟨Len w.val,w.property⟩
  le:=fun a c=>leM a.val c.val
  bit:=fun a w=>Bit a.val w.val

theorem add_literal (b:Base)(a c:Num b):((model b).add a c).val=addM a.val c.val := by
  change ofSeq _=_
  rw [←nr_exact a,←nr_exact c,addM_seq]
theorem mul_literal (b:Base)(a c:Num b):((model b).mul a c).val=mulM a.val c.val := by
  change ofSeq _=_
  rw [←nr_exact a,←nr_exact c,mulM_seq]

theorem omitted (b:Base):¬At b (ofSeq fun i=>(b.seq i)^(i+1)) := by
  rintro ⟨k,hk⟩
  have h:∀ᶠ i in (U:Filter Nat),False :=
    (((leM_seq _ _).mp hk).and ((b.large 1).and (eventually_above k))).mono fun i hi=>
      (not_lt_of_ge hi.1) (Nat.pow_lt_pow_right (by omega) (by omega))
  exact Filter.eventually_const.mp h

#print axioms rn_iff
#print axioms rn_add
#print axioms rn_mul
#print axioms nr_exact
#print axioms wr_exact
#print axioms at_initial
#print axioms add_literal
#print axioms mul_literal
#print axioms omitted
end
end ATG.PaperIHorizonCut1072
