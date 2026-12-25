import PaperIHorizonCut1072
import PaperI

/-! Actual complete candidate/reference records in the full initial quotient.
All adequacy assumptions concern ordinary finite literal simulations, not
nonstandard totality. The latter is a theorem from the polynomial bound. -/
namespace ATG.PaperIHorizonRecords1072
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.PaperIHorizonCut1072 Filter
noncomputable section
set_option maxHeartbeats 1500000

abbrev Bits := List Bool
abbrev Pair := Bits × Nat

def size (p:Pair):Nat := p.1.length+p.2+2

structure Spec where
  valid : Pair→Prop
  trace : Pair→Bits→Bits→Bits→Prop
  correct : Pair→Bits→Bits→Bits→Prop
  degree : Nat
  complete : ∀ p F, valid p → ∃ C R, trace p F C R ∧
    C.length≤(size p+F.length)^degree ∧ R.length≤(size p+F.length)^degree
  verdict_unique : ∀ p F C R C' R', trace p F C R → trace p F C' R' →
    (correct p F C R ↔ correct p F C' R')

def err (A:Spec)(p:Pair)(n:Nat):Prop :=
  ∃ F C R, F.length=n ∧ A.trace p F C R ∧ ¬A.correct p F C R

def standardH (A:Spec):Prop := ∀ p,A.valid p → ∃ n, err A p n

def smallError (A:Spec):Prop := PaperI.UniformError size A.valid (err A)

def allWords : Nat→List Bits
  | 0=>[[]]
  | k+1=>[]::((allWords k).map (false::·) ++ (allWords k).map (true::·))

theorem words_mem (k:Nat)(w:Bits)(h:w.length≤k):w∈allWords k := by
  induction k generalizing w with
  | zero=>have h':w=[]:=List.length_eq_zero_iff.mp (by omega);subst w;simp [allWords]
  | succ k ih=>
    cases w with
    | nil=>simp [allWords]
    | cons a w=>
      have hw : w.length≤k := by simp at h;omega
      cases a <;> simp [allWords,ih w hw]

theorem finite_pairs (floor:Nat):∃ cs:List Pair, ∀ p,size p≤floor→p∈cs := by
  refine ⟨(allWords floor).flatMap (fun w=>(List.range (floor+1)).map (fun c=>(w,c))),?_⟩
  intro p hp
  have h1:p.1.length≤floor:=by unfold size at hp;omega
  have h2:p.2<floor+1:=by unfold size at hp;omega
  apply List.mem_flatMap.mpr
  exact ⟨p.1,words_mem _ _ h1,List.mem_map.mpr ⟨p.2,List.mem_range.mpr h2,Prod.eta _⟩⟩

theorem choose_large (A:Spec)(h:standardH A)(hn:¬smallError A):
    ∀ i,∃ p,A.valid p ∧ i+2<size p ∧ PaperI.CorrectThrough (err A) p ((size p)^i) :=
  fun i=>PaperI.horizon_arbitrarily_large size A.valid (err A) (fun _ _=>by unfold size;omega) h finite_pairs hn i (i+2)

def valid {b:Base}(A:Spec)(E:Word b)(c:Num b):Prop :=
  ∀ᶠ i in (U:Filter Nat),A.valid (wr E i,nr c i)

def trace {b:Base}(A:Spec)(E:Word b)(c:Num b)(F C R:Word b):Prop :=
  ∀ᶠ i in (U:Filter Nat),A.trace (wr E i,nr c i) (wr F i) (wr C i) (wr R i)

def correct {b:Base}(A:Spec)(E:Word b)(c:Num b)(F C R:Word b):Prop :=
  ∀ᶠ i in (U:Filter Nat),A.correct (wr E i,nr c i) (wr F i) (wr C i) (wr R i)

def H (b:Base)(A:Spec):Prop :=
  ∀ E:Word b, ∀ c:Num b,valid A E c→∃ F C R:Word b,trace A E c F C R ∧ ¬correct A E c F C R
def T (b:Base)(A:Spec):Prop :=
  ∃ E:Word b, ∃ c:Num b,valid A E c ∧ ∀ F:Word b,∃ C R:Word b,trace A E c F C R ∧ correct A E c F C R

theorem T_not_H {b:Base}{A:Spec}(ht:T b A):¬H b A := by
  intro hh
  obtain ⟨E,c,hv,ht⟩:=ht
  obtain ⟨F,C,R,hr,hbad⟩:=hh E c hv
  obtain ⟨C',R',hr',hgood⟩:=ht F
  exact hbad (((hr.and hr').and hgood).mono fun i h=>
    (A.verdict_unique _ _ _ _ _ _ h.1.1 h.1.2).mpr h.2)

theorem valid_mk {b:Base}(A:Spec)(e:Nat→Bits)(c:Nat→Nat)(he:RW b e)(hc:RN b c):
    valid A (mkWord e he) (mkNum c hc) ↔ ∀ᶠ i in (U:Filter Nat),A.valid (e i,c i) := by
  unfold valid
  have h:= (wr_mk e he).and (nr_mk c hc)
  constructor <;> intro hp
  · exact (hp.and h).mono fun i hi=>by simpa only [hi.2.1,hi.2.2] using hi.1
  · exact (hp.and h).mono fun i hi=>by simpa only [hi.2.1,hi.2.2] using hi.1

/-- Actual interpretation of any fixed five-coordinate relation; changing
representatives never changes a valid complete trace or verdict. -/
theorem rel_mk {b:Base}(P:Pair→Bits→Bits→Bits→Prop)
    (E:Word b)(c:Num b)(F:Word b)(C R:Nat→Bits)(hC:RW b C)(hR:RW b R):
    (∀ᶠ i in (U:Filter Nat),P (wr E i,nr c i) (wr F i) (wr (mkWord C hC) i) (wr (mkWord R hR) i)) ↔
      ∀ᶠ i in (U:Filter Nat),P (wr E i,nr c i) (wr F i) (C i) (R i) := by
  have h:=(wr_mk C hC).and (wr_mk R hR)
  constructor <;> intro hp
  · exact (hp.and h).mono fun i hi=>by simpa only [hi.2.1,hi.2.2] using hi.1
  · exact (hp.and h).mono fun i hi=>by simpa only [hi.2.1,hi.2.2] using hi.1

theorem parameter_retained {b:Base}(E:Word b)(c:Num b):
    RN b (fun i=>size (wr E i,nr c i)) :=
  rn_add (rn_add (wr_ret E) (nr_ret c)) (rn_const b 2)

theorem records_bound {b:Base}(A:Spec)(E:Word b)(c:Num b)(F:Word b):
    RN b (fun i=>(size (wr E i,nr c i)+(wr F i).length)^A.degree) :=
  rn_pow (rn_add (parameter_retained E c) (wr_ret F)) A.degree

theorem select {X:Type}{Y:Type}[Nonempty X][Nonempty Y](Q:Nat→X→Y→Prop)
    (h:∀ᶠ i in (U:Filter Nat),∃ x y,Q i x y):
    ∃ f:Nat→X,∃ g:Nat→Y,∀ᶠ i in (U:Filter Nat),Q i (f i) (g i) := by
  classical
  let z : Nat→X×Y := fun i=>if hi:∃ z:X×Y,Q i z.1 z.2 then Classical.choose hi else Classical.choice inferInstance
  refine ⟨fun i=>(z i).1,fun i=>(z i).2,?_⟩
  exact h.mono fun i hi=>by
    obtain ⟨x,y,hxy⟩:=hi
    have h' : ∃ z:X×Y,Q i z.1 z.2 := ⟨(x,y),hxy⟩
    simpa only [z,dif_pos h'] using Classical.choose_spec h'

/-- Bounded ordinary records lift into *every* full arithmetic-length cut. -/
theorem complete_cut {b:Base}(A:Spec)(E:Word b)(c:Num b)(F:Word b)(hv:valid A E c):
    ∃ C R:Word b,trace A E c F C R := by
  have he := hv.mono fun i hi=>A.complete (wr E i,nr c i) (wr F i) hi
  obtain ⟨C,R,h⟩ := select _ he
  have hC : RW b C := rn_mono (records_bound A E c F) (h.mono fun i hi=>hi.2.1)
  have hR : RW b R := rn_mono (records_bound A E c F) (h.mono fun i hi=>hi.2.2)
  exact ⟨mkWord C hC,mkWord R hR,(rel_mk A.trace E c F C R hC hR).mpr (h.mono fun i hi=>hi.1)⟩

#print axioms finite_pairs
#print axioms choose_large
#print axioms T_not_H
#print axioms rel_mk
#print axioms complete_cut
end
end ATG.PaperIHorizonRecords1072
