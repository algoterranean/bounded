import PaperIHardActualAppointments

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

theorem hard_seed_actual_appointments_cofinal (H : Nat→Nat) (host : HardPoint→Nat) (hf : HardFinite H host) :
    ∃ x : Nat→HardPoint,∃ ts : Nat→List Nat,
      (∀ i,i≤(x i).t) ∧ (∀ i,(ts i).length=i) ∧
      (∀ i j,(ts i).getD j 0≤(x i).time) ∧
      let G:=hardAdviceSeed 1 H host (fun x=>joined x.layout) HardPoint.metadata x ts
      let C:=hardPrefixFamily G (.advice 7) (.advice 8) (.add (.advice 2) .one) codeProg (hardLongProg (.advice 2))
      let T:=namedNum G (.advice 6)
      PathOmission G (fun i=>(x i).layout) ∧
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
  refine ⟨x,ts,hx,hlen,hb,ho,hlower,?_,?_⟩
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


#print axioms hard_seed_actual_appointments_cofinal
end
end PaperI.HardNative
