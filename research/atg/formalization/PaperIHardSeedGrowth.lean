import PaperIPMMPortfolioScale
import PaperIHardConcreteSeed
import PaperIAdviceTheory

namespace PaperI.PMM
open PaperI.HardNative PaperI.AdviceTheory
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceAppointment
open ATG.GuardedAdviceEncoding ATG.NonstandardArithmetic Filter
open ATG.PaperII ATG.PaperII.RawParser PaperI.Native
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem hardPoint_joined_length (x : HardPoint) :
    (joined x.layout).length=joinedLength x.t := by
  let L:=x.layout
  have hf:=hardPoint_fits x
  have hpos:0<widthN x.t:=Nat.pow_pos (by decide)
  have hstat:=hardLayout_fits x.t x.ht (fun _ _=>0) (fun _ _ _ _=>hpos)
  have he:(staticLayout x.t)=nextConst L 0:=rfl
  change (joined L).length=joinedLength x.t
  unfold joinedLength joined
  rw [List.length_append,List.length_append,marked_length,marked_length,←pathWire_exact L hf,←pathWire_exact (staticLayout x.t) hstat]
  simp only [List.length_map]
  rw [he,pathWire_edge_independent]
  rfl

theorem hard_seed_growth_of_length_bound (H : Nat→Nat) (a : Nat)
    (hA:∀ t≥3,joinedLength t≤2^(a*t))
    (x : Nat→HardPoint) (ts : Nat→List Nat)
    (hx:∀ i,i≤(x i).t) (hb:∀ i j,(ts i).getD j 0≤(x i).time) :
    HullGrowth (hardAdviceSeed 1 H (fun x=>2^((a+2)*x.t))
      (fun x=>joined x.layout) HardPoint.metadata x ts) := by
  apply hull_growth
  · intro k
    obtain ⟨b,V,hV⟩ := portfolio_scale a hA 0 k
    apply (eventually_above V).mono
    intro i hi
    change packSize (joined (x i).layout).length k≤2^((a+2)*(x i).t)+2
    rw [hardPoint_joined_length]
    exact (hV (x i).t (hi.le.trans (hx i))).1
  · apply Filter.Eventually.of_forall
    intro i j
    change combineAdvice ((x i).metadata) (fun k=>(ts i).getD k 0) j≤(x i).time
    exact combineAdvice_bounded _ _ _ (hard_meta_bound (x i)) (hb i) j

#print axioms hardPoint_joined_length
#print axioms hard_seed_growth_of_length_bound
end
end PaperI.PMM
