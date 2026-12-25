import PaperIHardReservedTerminal
import PaperIHardHullPullback
import PaperIHardGeneratorBounds
import PaperIAdviceTheory

/-! Concrete same hard generator seed: joined marked native code and
actual path CNF, six fixed ordinary numeric metadata words and the literal
common appointment budget. Source finite avoidance is uniform over all
bounded advice-list values. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperII ATG.PaperII.RawParser PaperI.Native PaperI.NativeFormula
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceAppointment
open ATG.CoordinateResourcePrograms ATG.NonstandardArithmetic Filter
open ATG.GuardedAdviceEncoding (T)
open PaperI.TerminalAmbient PaperI.AppointmentFair
noncomputable section
set_option maxHeartbeats 1000000

structure HardPoint where
  t : Nat
  next : Nat→Nat→Nat
  ht : 3≤t
  next_lt : ∀ j<heightK t,∀ v<widthN t,next j v<widthN t

def HardPoint.layout (x : HardPoint) := hardLayout x.t x.next
def HardPoint.time (x : HardPoint) := T (joined x.layout).length
def HardPoint.metadata (x : HardPoint) : List Nat :=
  [codeSize x.layout,(encodeCNF (pathCNF x.layout)).length,x.layout.h,x.layout.N,x.layout.k,pathBase x.layout,x.time,x.layout.q,width x.layout.q]

theorem hardPoint_fits (x : HardPoint) : Fits x.layout :=
  hardLayout_fits x.t x.ht x.next x.next_lt

theorem hard_meta_bound (x : HardPoint) (j : Nat) : x.metadata.getD j 0≤x.time := by
  let L:=x.layout
  have HF: Fits L := hardPoint_fits x
  have hcode : codeSize L≤(joined L).length := by
    change codeSize L≤(marked L++encodeCNF (pathCNF L)).length
    rw [List.length_append,marked_length]
    unfold codeSize
    omega
  have hcnf : (encodeCNF (pathCNF L)).length≤(joined L).length := by
    change _≤(marked L++encodeCNF (pathCNF L)).length
    simp
  have hq : L.q≤codeSize L := by unfold codeSize;omega
  have hbase : pathBase L≤L.q := by have hf:=HF.fit;unfold endLive at hf;omega
  have hN : L.N≤L.q := by
    have hf:=HF.fit
    unfold endLive at hf
    have hh : L.N≤(L.k+1)*L.N := by
      rw [Nat.add_mul,Nat.one_mul];omega
    omega
  have hk : L.k≤L.N := by
    change x.t/2≤2^x.t
    have hh:=exp_room x.t x.ht
    omega
  have hh : L.h=L.k := rfl
  have htime : (joined L).length≤x.time := by
    change _≤1+24*(joined L).length
    omega
  change ([codeSize L,(encodeCNF (pathCNF L)).length,L.h,L.N,L.k,pathBase L,x.time,L.q,width L.q] : List Nat).getD j 0≤x.time
  have h0 := hcode.trans htime
  have h1 := hcnf.trans htime
  have h2 := hN.trans (hq.trans h0)
  have h3 := hk.trans h2
  have h4 := hbase.trans (hq.trans h0)
  have hq' := hq.trans h0
  have hwidth : width L.q≤x.time := by
    have hq1 : L.q+2≤codeSize L := by unfold codeSize;omega
    have hw : width L.q≤L.q+2 := by
      unfold width
      have hh:=Nat.log2_le_self (L.q+1)
      omega
    exact hw.trans (hq1.trans h0)
  by_cases hj:j<9
  · interval_cases j <;> simp_all
  · have hh : ([codeSize L,(encodeCNF (pathCNF L)).length,L.h,L.N,L.k,pathBase L,x.time,L.q,width L.q] : List Nat).length≤j := by simp;omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hh]

/-- This is the exact finite PMM omission interface remaining for the
switching lower-bound proof: finite list of actual enumerated programs,
all ordinary bounded numeric advice, at one common hard matching source. -/
def HardFinite (H : Nat→Nat) (host : HardPoint→Nat) : Prop :=
  ∀ k,∃ x : HardPoint,k≤x.t ∧
    ∀ a : Nat→Nat,(∀ j,a j≤x.time)→∀ j<k,
      verify (encodeCNF (pathCNF x.layout))
        (getS (runA 1 H (host x) (joined x.layout) a (codeAt j)))≠true

theorem actual_hard_reserved_seed (H : Nat→Nat) (host : HardPoint→Nat) (C : HardPoint→Nat→Bits)
    (hf : HardFinite H host) :
    ∃ x : Nat→HardPoint,∃ ts : Nat→List Nat,
      (∀ i,i≤(x i).t) ∧ (∀ i,(ts i).length=i) ∧ (∀ i j,(ts i).getD j 0≤(x i).time) ∧
      let G:=hardAdviceSeed 1 H host (fun x=>joined x.layout) HardPoint.metadata x ts
      PathOmission G (fun i=>(x i).layout) ∧
      (∀ A : AProgram,∀ᶠ i in (U : Filter Nat),
        PaperI.TerminalAmbient.Selected listModel (fun j=>Yes listModel (sr G A i) (C (x i) j)) ((x i).time)
          ((ts i).getD (slot (fun j=>support (codeAt j)) (Encodable.encode A)) 0)) ∧
      (∀ d≥2,∀ ν s,¬Holds (hull G) ν s (LowerExpanded d)) := by
  obtain ⟨x,ts,hx,hlen,hb,ho,hs⟩ := fair_reserved_seed 1 H HardPoint.t HardPoint.time host
    (fun x=>joined x.layout) HardPoint.metadata C
    (fun x w=>verify (encodeCNF (pathCNF x.layout)) w≠true) hard_meta_bound hf
  let G:=hardAdviceSeed 1 H host (fun x=>joined x.layout) HardPoint.metadata x ts
  refine ⟨x,ts,hx,hlen,hb,ho,hs,?_⟩
  have hm : ∀ i,((x i).metadata).length=9 := fun _=>rfl
  have hmeta (j : Nat) (hj:j<9) (i : Nat) :
      nr G (.advice j) i=((x i).metadata).getD j 0 :=
    reserved_named_metadata 1 H host (fun x=>joined x.layout) HardPoint.metadata 9 x ts hm hj i
  have hcode : ∀ᶠ i in (U : Filter Nat),sr G codeProg i=marked (x i).layout := by
    apply Filter.Eventually.of_forall
    intro i
    change getS (runA 1 H (host (x i)) (joined (x i).layout) (G.advice i) codeProg)=_
    apply codeProg_exact
    have hh:=hmeta 0 (by decide) i
    exact hh
  have hmeta' : ∀ᶠ i in (U : Filter Nat),nr G (.advice 2) i=(x i).layout.h∧
      nr G (.advice 3) i=(x i).layout.N∧nr G (.advice 4) i=(x i).layout.k∧
      nr G (.advice 5) i=pathBase (x i).layout := by
    exact Filter.Eventually.of_forall fun i=>⟨hmeta 2 (by decide) i,hmeta 3 (by decide) i,
      hmeta 4 (by decide) i,hmeta 5 (by decide) i⟩
  intro d hd ν s
  exact hull_refutes_expanded_lower G (fun i=>(x i).t) (fun i=>(x i).next) (fun i=>(x i).layout)
    (fun _=>rfl) (Filter.Eventually.of_forall fun i=>(x i).ht)
    (Filter.Eventually.of_forall fun i=>(x i).next_lt) ho d hd
    codeProg (.advice 2) (.advice 3) (.advice 4) (.advice 5) hcode hmeta' ν s

#print axioms hardPoint_fits
#print axioms hard_meta_bound
#print axioms actual_hard_reserved_seed
end
end PaperI.HardNative
