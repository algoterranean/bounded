import BodyLive
/-! Actual four-tick orientation discriminator for readable width>=2
and opposite mode-flag tape; inspect physical tape0 cell2, rewind to origin. -/
namespace ATG.PaperII.BodyOrientation1454
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.UnaryHalve1349 (cfg scanned)
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.StatusStrip1308 (put_same)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option linter.unusedSimpArgs false

def code:Code:=ThresholdNative1365.code false

theorem legal:Legal .search code:=ThresholdNative1365.legal false

def C (mir mode:Bool) (T s h p w:Nat) (o:Bits):Config:=out (cfg T s h p 0 ((if mir then ModeCleanup1422.aux mode else countCell w)) ((if mir then countCell w else ModeCleanup1422.aux mode))) o

theorem state_of (mir mode:Bool) (T s h p w:Nat) (o:Bits):(C mir mode T s h p w o).state=s:=rfl

theorem rule_exact (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<5) (hf:f i<3) (hg:g j<3):
    actualRule .search code F (out (cfg T s h i j f g) o)=ThresholdNative1365.row s (f i) (g j):=by
  exact ThresholdNative1365.actual_rule false F T s h i j f g hi hj hs hf hg

theorem step_exact (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<5) (hf:f i<3) (hg:g j<3):
    step .search (some code) F (out (cfg T s h i j f g) o)=applyRow .search F (out (cfg T s h i j f g) o) (ThresholdNative1365.row s (f i) (g j)):=by
  rw [step]
  change (if s<5 then _ else _)=_
  rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ hi hj hs hf hg]

theorem first_lt (mir mode:Bool) (w j:Nat):(if mir then ModeCleanup1422.aux mode else countCell w) j<3:=by cases mir <;> first | exact count_lt _ _ | exact WidenHeaderLink1438.aux_lt _ _
theorem second_lt (mir mode:Bool) (w j:Nat):(if mir then countCell w else ModeCleanup1422.aux mode) j<3:=by cases mir <;> first | exact count_lt _ _ | exact WidenHeaderLink1438.aux_lt _ _

theorem start (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hh:h≤F.length+1):
    step .search (some code) F (C mir mode T 0 h 0 w o)=C mir mode T 1 h 1 w o:=by
  unfold C
  rw [step_exact _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (first_lt mir mode w _) (second_lt mir mode w _)]
  rw [show ThresholdNative1365.row 0 ((if mir then ModeCleanup1422.aux mode else countCell w) 0) ((if mir then countCell w else ModeCleanup1422.aux mode) 0)=⟨1,[(if mir then ModeCleanup1422.aux mode else countCell w) 0,(if mir then countCell w else ModeCleanup1422.aux mode) 0,1,2,1,0]⟩ by rfl]
  simpa [ThresholdNative1365.orient,put_same,moveInput,moveHead,Nat.min_eq_right hh] using SuffixReader1389.orient_apply false F T 0 h 0 0 1 ((if mir then ModeCleanup1422.aux mode else countCell w) 0) ((if mir then countCell w else ModeCleanup1422.aux mode) 0) 1 2 1 ((if mir then ModeCleanup1422.aux mode else countCell w)) ((if mir then countCell w else ModeCleanup1422.aux mode)) o (Nat.zero_le _) (Nat.zero_le _)

theorem advance (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hT:2≤T) (hh:h≤F.length+1):
    step .search (some code) F (C mir mode T 1 h 1 w o)=C mir mode T 2 h 2 w o:=by
  unfold C
  rw [step_exact _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _) (by decide) (first_lt mir mode w _) (second_lt mir mode w _)]
  rw [show ThresholdNative1365.row 1 ((if mir then ModeCleanup1422.aux mode else countCell w) 1) ((if mir then countCell w else ModeCleanup1422.aux mode) 0)=⟨2,[(if mir then ModeCleanup1422.aux mode else countCell w) 1,(if mir then countCell w else ModeCleanup1422.aux mode) 0,1,2,1,0]⟩ by rfl]
  simpa [ThresholdNative1365.orient,put_same,moveInput,moveHead,Nat.min_eq_right hh] using SuffixReader1389.orient_apply false F T 1 h 1 0 2 ((if mir then ModeCleanup1422.aux mode else countCell w) 1) ((if mir then countCell w else ModeCleanup1422.aux mode) 0) 1 2 1 ((if mir then ModeCleanup1422.aux mode else countCell w)) ((if mir then countCell w else ModeCleanup1422.aux mode)) o (by omega) (Nat.zero_le _)

theorem probe (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hw:2≤w) (hT:2≤T) (hh:h≤F.length+1):
    step .search (some code) F (C mir mode T 2 h 2 w o)=C mir mode T (if mir then 4 else 3) h 1 w o:=by
  unfold C
  rw [step_exact _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _) (by decide) (first_lt mir mode w _) (second_lt mir mode w _)]
  rw [show ThresholdNative1365.row 2 ((if mir then ModeCleanup1422.aux mode else countCell w) 2) ((if mir then countCell w else ModeCleanup1422.aux mode) 0)=⟨if mir then 4 else 3,[(if mir then ModeCleanup1422.aux mode else countCell w) 2,(if mir then countCell w else ModeCleanup1422.aux mode) 0,1,0,1,0]⟩ by cases mir <;> simp [ThresholdNative1365.row,countCell,hw,ModeCleanup1422.aux,ATG.PaperII.StatusStrip1308.put]]
  simpa [ThresholdNative1365.orient,put_same,moveInput,moveHead,Nat.min_eq_right hh] using SuffixReader1389.orient_apply false F T 2 h 2 0 (if mir then 4 else 3) ((if mir then ModeCleanup1422.aux mode else countCell w) 2) ((if mir then countCell w else ModeCleanup1422.aux mode) 0) 1 0 1 ((if mir then ModeCleanup1422.aux mode else countCell w)) ((if mir then countCell w else ModeCleanup1422.aux mode)) o hT (Nat.zero_le _)

theorem finish (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hT:2≤T) (hh:h≤F.length+1):
    step .search (some code) F (C mir mode T (if mir then 4 else 3) h 1 w o)=C mir mode T (if mir then 6 else 5) h 0 w o:=by
  unfold C
  have hs:(if mir then 4 else 3)<5:=by cases mir <;> decide
  rw [step_exact _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _) hs (first_lt mir mode w _) (second_lt mir mode w _)]
  rw [show ThresholdNative1365.row (if mir then 4 else 3) ((if mir then ModeCleanup1422.aux mode else countCell w) 1) ((if mir then countCell w else ModeCleanup1422.aux mode) 0)=⟨if mir then 6 else 5,[(if mir then ModeCleanup1422.aux mode else countCell w) 1,(if mir then countCell w else ModeCleanup1422.aux mode) 0,1,0,1,0]⟩ by cases mir <;> rfl]
  simpa [ThresholdNative1365.orient,put_same,moveInput,moveHead,Nat.min_eq_right hh] using SuffixReader1389.orient_apply false F T (if mir then 4 else 3) h 1 0 (if mir then 6 else 5) ((if mir then ModeCleanup1422.aux mode else countCell w) 1) ((if mir then countCell w else ModeCleanup1422.aux mode) 0) 1 0 1 ((if mir then ModeCleanup1422.aux mode else countCell w)) ((if mir then countCell w else ModeCleanup1422.aux mode)) o (by omega) (Nat.zero_le _)

theorem run (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hw:2≤w) (hT:2≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (C mir mode T 0 h 0 w o) 4=C mir mode T (if mir then 6 else 5) h 0 w o:=by
  rw [iterate,iterate,iterate,iterate,iterate,start mir mode F T h w o hh,advance mir mode F T h w o hT hh,probe mir mode F T h w o hw hT hh,finish mir mode F T h w o hT hh]

theorem live (mir mode:Bool) (F:Bits) (T h w j:Nat) (o:Bits) (hw:2≤w) (hT:2≤T) (hh:h≤F.length+1) (hj:j<4):
    (iterate (step .search (some code) F) (C mir mode T 0 h 0 w o) j).state<5:=by
  have he:j=0∨j=1∨j=2∨j=3:=by omega
  rcases he with rfl|rfl|rfl|rfl
  · rw [iterate,state_of];decide
  · rw [iterate,iterate,start mir mode F T h w o hh,state_of];decide
  · rw [iterate,iterate,iterate,start mir mode F T h w o hh,advance mir mode F T h w o hT hh,state_of];decide
  · rw [iterate,iterate,iterate,iterate,start mir mode F T h w o hh,advance mir mode F T h w o hT hh,probe mir mode F T h w o hw hT hh,state_of];cases mir <;> decide

theorem ready_ext (mir mode:Bool) (T h w:Nat) (o:Bits):C mir mode T 0 h 0 w o=ExtendWidth1446.C mir mode T 0 h 0 w o:=by cases mir <;> rfl

theorem width_two (q:Nat) (hq:0<q):2≤width q:=by unfold width;have h:Nat.log2 (q+1)≥1:=(Nat.le_log2 (by omega : q+1≠0)).mpr (by simp;omega);omega

#print axioms run
#print axioms ready_ext
#print axioms width_two
end ATG.PaperII.BodyOrientation1454
