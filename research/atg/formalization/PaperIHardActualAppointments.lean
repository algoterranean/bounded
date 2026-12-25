import PaperIHardConcreteSeed
import PaperIHardJointTerminal
import BoundedSelectorEval

/-! Instantiate the actual reserved appointment family with an advice-
independent standard input, marked all-false word of length h+1. The
coordinate compiler is exactly the chosen native common prefix CNF. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperII PaperI.Native PaperI.NativeFormula
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.CoordinateResourcePrograms (getS getN getNS getSS numEnv strEnv Value)
open ATG.CanonicalStrings ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.StandardV0 ATG.BoundedSelectorEval PaperI.TerminalAmbient PaperI.PrefixStandard PaperI.OrdinaryVerifier
noncomputable section
set_option maxHeartbeats 1500000

def hardLongInput (h : Nat) : Bits := List.replicate (h+1) false
def hardLongProg (h : AProgram) : AProgram :=
  .comp (.eq (.var 0) (.var 1)) (.consN (.add h .one) .nilN) .nilS (.add (.add h .one) .one)

theorem longProg_run (G : AdviceSeed) (h : AProgram) (i : Nat) :
    sr G (hardLongProg h) i=mark (hardLongInput (nr G h i)) := by
  let r:=nr G h i
  change trim (comp (.eq (.var 0) (.var 1)) (numEnv (Value.nums [r+1])) (strEnv (Value.strs [])) (r+1+1))=
    mark (hardLongInput r)
  apply canon_ext (trim_canon _) (Or.inr (by simp [mark]))
  intro j
  rw [trim_bit]
  by_cases hj:j<r+1+1
  · have he := comp_bit (.eq (.var 0) (.var 1)) (numEnv (Value.nums [r+1])) (strEnv (Value.strs [])) (r+1+1) j hj
    change raw.bit j _↔_
    rw [he]
    change j=r+1↔rawBit j (mark (hardLongInput r))
    simp [rawBit,mark,hardLongInput,List.getElem?_append,List.getElem?_replicate]
    by_cases hh:j<r+1
    · simp [hh,show j≠r+1 by omega]
    · have h:j=r+1:=by omega
      subst j
      simp
  · have hlen := comp_length (.eq (.var 0) (.var 1)) (numEnv (Value.nums [r+1])) (strEnv (Value.strs [])) (r+1+1)
    constructor
    · intro h;exact (hj (hlen ▸ rawBit_lt h)).elim
    · intro h;have hh:=rawBit_lt h;simp [mark,hardLongInput] at hh;omega

def hardPointPrefixFamily (x : HardPoint) (j : Nat) : Bits :=
  let L:=x.layout
  let ν : NEnv stdCanonical:=nTuple L.q (width L.q) (L.h+1) j
  let s : SEnv stdCanonical:=sTuple ⟨marked L,marked_canon L⟩ ⟨[],Or.inl rfl⟩
    ⟨mark (hardLongInput L.h),std_mark_canon _⟩
  (hardCompilerRaw stdCanonical std_satisfies_V0 (hardArgs stdCanonical ν s) s).val

theorem hardPointPrefixFamily_agrees (G : AdviceSeed) (x : Nat→HardPoint)
    (hm : ∀ i j,j<9→nr G (.advice j) i=((x i).metadata).getD j 0)
    (hcode : ∀ i,sr G codeProg i=marked (x i).layout)
    (j : (hull G).Num) :
    (emb G).str (hardPrefixFamily G (.advice 7) (.advice 8) (.add (.advice 2) .one) codeProg (hardLongProg (.advice 2)) j)=
      ofStrings (fun i=>hardPointPrefixFamily (x i) (nr G (nName G j) i)) := by
  rw [hardPrefixFamily_coordinates]
  exact (str_seq_eq _ _).mpr (Filter.Eventually.of_forall fun i=>by
    have hq : nr G (.advice 7) i=(x i).layout.q := hm i 7 (by decide)
    have hb : nr G (.advice 8) i=width (x i).layout.q := hm i 8 (by decide)
    have hh : nr G (.advice 2) i=(x i).layout.h := hm i 2 (by decide)
    have hn : nr G (.add (.advice 2) .one) i=(x i).layout.h+1 := by
      change nr G (.advice 2) i+1=_
      rw [hh]
    have hF : sr G (hardLongProg (.advice 2)) i=mark (hardLongInput (x i).layout.h) := by rw [longProg_run,hh]
    unfold hardPrefixStandard hardPointPrefixFamily
    have hν : nTuple (nr G (.advice 7) i) (nr G (.advice 8) i) (nr G (.add (.advice 2) .one) i) (nr G (nName G j) i)=
        (nTuple (x i).layout.q (width (x i).layout.q) ((x i).layout.h+1) (nr G (nName G j) i) : NEnv stdCanonical) := by rw [hq,hb,hn]
    have hs : sTuple (⟨sr G codeProg i,sr_canon G codeProg i⟩ : stdCanonical.Str) ⟨[],Or.inl rfl⟩
      ⟨sr G (hardLongProg (.advice 2)) i,sr_canon G _ _⟩=
      sTuple (⟨marked (x i).layout,marked_canon _⟩ : stdCanonical.Str) ⟨[],Or.inl rfl⟩
        ⟨mark (hardLongInput (x i).layout.h),std_mark_canon _⟩ := by
      have he: (⟨sr G codeProg i,sr_canon G codeProg i⟩ : stdCanonical.Str)=⟨marked (x i).layout,marked_canon _⟩ := Subtype.ext (hcode i)
      have hf: (⟨sr G (hardLongProg (.advice 2)) i,sr_canon G _ _⟩ : stdCanonical.Str)=⟨mark (hardLongInput (x i).layout.h),std_mark_canon _⟩ := Subtype.ext hF
      rw [he,hf]
    rw [hν,hs])

/-- The actual common hard seed now has the literal represented native
prefix family with genuine appointed boundaries and missing full prefix,
simultaneously with all fixed expanded lower failures. Only actual
through-zero and extension histories remain to yield TD refutation. -/
theorem hard_seed_actual_appointments (H : Nat→Nat) (host : HardPoint→Nat) (hf : HardFinite H host) :
    ∃ x : Nat→HardPoint,∃ ts : Nat→List Nat,
      let G:=hardAdviceSeed 1 H host (fun x=>joined x.layout) HardPoint.metadata x ts
      let C:=hardPrefixFamily G (.advice 7) (.advice 8) (.add (.advice 2) .one) codeProg (hardLongProg (.advice 2))
      let T:=namedNum G (.advice 6)
      (∀ d≥2,∀ ν s,¬Holds (hull G) ν s (LowerExpanded d))∧
      (∀ A : (hull G).Str,∃ z : (hull G).Num,PaperI.TerminalAmbient.Selected (hull G)
        (fun j=>Yes ambient ((emb G).str A) ((emb G).str (C j))) T z)∧
      ¬OrdinarySatI (hull G) (C T) := by
  obtain ⟨x,ts,hx,hlen,hb,ho,hsel,hlower⟩:=actual_hard_reserved_seed H host hardPointPrefixFamily hf
  let G:=hardAdviceSeed 1 H host (fun x=>joined x.layout) HardPoint.metadata x ts
  let C:=hardPrefixFamily G (.advice 7) (.advice 8) (.add (.advice 2) .one) codeProg (hardLongProg (.advice 2))
  let T:=namedNum G (.advice 6)
  have hmeta (i j : Nat) (hj:j<9) :
      nr G (.advice j) i=((x i).metadata).getD j 0 :=
    reserved_named_metadata 1 H host (fun x=>joined x.layout) HardPoint.metadata 9 x ts (fun _=>rfl) hj i
  have hcode : ∀ i,sr G codeProg i=marked (x i).layout := by
    intro i
    change getS (runA 1 H (host (x i)) (joined (x i).layout) (G.advice i) codeProg)=_
    exact codeProg_exact _ _ _ _ _ (hmeta i 0 (by decide))
  have ht : ∀ᶠ i in (U : Filter Nat),nr G (.advice 6) i=(x i).time :=
    Filter.Eventually.of_forall fun i=>hmeta i 6 (by decide)
  have hC : ∀ j,(emb G).str (C j)=
      ofStrings (fun i=>hardPointPrefixFamily (x i) (nr G (nName G j) i)) :=
    hardPointPrefixFamily_agrees G x hmeta hcode
  refine ⟨x,ts,hlower,?_,?_⟩
  · intro A
    exact reserved_hull_appointment 1 H HardPoint.time host (fun x=>joined x.layout)
      HardPoint.metadata 9 x ts (fun _=>rfl) hardPointPrefixFamily hsel (.advice 6) ht C hC A
  · apply hardPrefix_top_missing G (fun i=>(x i).layout)
      (Filter.Eventually.of_forall fun i=>hardPoint_fits (x i)) ho (.advice 7) (.advice 8)
      (.add (.advice 2) .one) (.advice 6) (.advice 2) (.advice 3) (.advice 4) (.advice 5)
      codeProg (hardLongProg (.advice 2)) (fun i=>hardLongInput (x i).layout.h)
    · exact Filter.Eventually.of_forall fun i=>⟨hcode i,by rw [longProg_run,show nr G (.advice 2) i=(x i).layout.h from hmeta i 2 (by decide)]⟩
    · apply Filter.Eventually.of_forall
      intro i
      have hh : nr G (.advice 2) i=(x i).layout.h := hmeta i 2 (by decide)
      have hn : nr G (.add (.advice 2) .one) i=(hardLongInput (x i).layout.h).length := by
        change nr G (.advice 2) i+1=_
        simp [hardLongInput,hh]
      refine ⟨hmeta i 7 (by decide),hmeta i 8 (by decide),hn,hh,hmeta i 3 (by decide),
        hmeta i 4 (by decide),hmeta i 5 (by decide),by simp [hardLongInput],?_⟩
      rw [show nr G (.advice 6) i=(x i).time from hmeta i 6 (by decide)]
      have Hf:=hardPoint_fits (x i)
      have hq : (x i).layout.q≤(joined (x i).layout).length := by
        change (x i).layout.q≤(marked (x i).layout++encodeCNF (pathCNF (x i).layout)).length
        rw [List.length_append,marked_length];omega
      have hk : (x i).layout.k≤(x i).layout.q := by
        have hh:=Hf.fit
        unfold endLive at hh
        have hn:(x i).layout.k≤((x i).layout.k+1)*(x i).layout.N :=
          calc
            _≤((x i).layout.k+1)*1 := by simp
            _≤_ := Nat.mul_le_mul_left _ Hf.npos
        omega
      have hh : (x i).layout.h=(x i).layout.k := rfl
      have hp := qpos (x i).layout Hf
      change _≤1+24*(joined (x i).layout).length
      omega

#print axioms longProg_run
#print axioms hardPointPrefixFamily_agrees
#print axioms hard_seed_actual_appointments
end
end PaperI.HardNative
