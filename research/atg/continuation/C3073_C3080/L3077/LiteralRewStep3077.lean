import RewindAnyCore3077
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

theorem literalRewBlank3077(sat:Bool)(a:Nat):
    liveDest3029 (if sat then 8 else 7) a 0=(if sat then 31 else 24)∧
    liveActions3029 (if sat then 8 else 7) a 0=[0,0,0,0,0,1,1,1,1,1,1]:=by
  cases sat <;> exact ⟨rfl,rfl⟩

theorem literalRewNonblank3077(sat:Bool)(a w:Nat)(hw:0<w)(hw3:w<3):
    liveDest3029 (if sat then 8 else 7) a w=(if sat then 8 else 7)∧
    liveActions3029 (if sat then 8 else 7) a w=[w,0,0,0,0,1,0,1,1,1,1]:=by
  have h:w=1∨w=2:=by omega
  rcases h with rfl|rfl <;> cases sat <;> exact ⟨rfl,rfl⟩

-- Actual rewind pair at nonblank cell: preserve trit and move left.
include P in
theorem literalRewindLeft3077(n T x h row j W F:A.α)(sat:Bool)
    (hn:leP A n T)(hh:leP A h (A.succ n))(hj:ltP A j n)(hp:leP A (A.succ j) T)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (f0:RowFrame3021 A P q b n T x W row h (num M (if sat then 8 else 7)) (A.succ j) A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) h (num M (if sat then 8 else 7)) j A.zero):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  obtain ⟨w,hw,hw3,hr⟩:=rewindDigit3029 A P n T x row j W hj hp
    (frameTape3021 A P q b n T x W row h _ _ _ f0)
  have hp1:leP A j T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hp
  apply rewindAnyCore3077 A P n T x h row (A.succ j) j W F (if sat then 8 else 7) (if sat then 8 else 7) w (by cases sat <;> decide) hn hh hp hp1 hw3 (by cases sat <;> decide) hrank f0 f1 hr
  · exact fun a=>(literalRewNonblank3077 sat a w hw hw3).1
  · intro a;rw [(literalRewNonblank3077 sat a w hw hw3).2]
    exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · intro a;rw [(literalRewNonblank3077 sat a w hw hw3).2]
    exact Or.inl ⟨rfl,Or.inr (scEq3005 A P j).symm⟩
  · intro a;rw [(literalRewNonblank3077 sat a w hw hw3).2];rfl

-- Origin blank exits rewind state2 to state3; heads/tape held.
include P in
theorem literalRewindExit3077(n T x h row W F:A.α)(sat:Bool)
    (hn:leP A n T)(hh:leP A h (A.succ n))
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (f0:RowFrame3021 A P q b n T x W row h (num M (if sat then 8 else 7)) A.zero A.zero)
    (f1:RowFrame3021 A P q b n T x W (sc M row) h (num M (if sat then 31 else 24)) A.zero A.zero):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F)
      (dynStep .decision (free 4) 0):=by
  have hr:=rewindOrigin3029 A P n T x row W (frameTape3021 A P q b n T x W row h _ _ _ f0)
  apply rewindAnyCore3077 A P n T x h row A.zero A.zero W F (if sat then 8 else 7) (if sat then 31 else 24) 0 (by cases sat <;> decide) hn hh (zero_le A C _) (zero_le A C _) (by decide) (by cases sat <;> decide) hrank f0 f1 hr
  · exact fun a=>(literalRewBlank3077 sat a).1
  · intro a;rw [(literalRewBlank3077 sat a).2]
    exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · intro a;rw [(literalRewBlank3077 sat a).2]
    exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · intro a;rw [(literalRewBlank3077 sat a).2];rfl

#print axioms literalRewindLeft3077
#print axioms literalRewindExit3077
end ATG.PAResearch.L2781
