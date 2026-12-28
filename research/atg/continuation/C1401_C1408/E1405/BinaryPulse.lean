import SuffixReader
/-! A genuine width-bounded ripple increment pulse. The readable unary
width uses trit 1 for binary zero, trit 2 for binary one. The opposite
one-cell marked tape acts as a lockstep origin reference. Native YES
means the increment fit; NO means overflow. No input cursor movement. -/
namespace ATG.PaperII.BinaryPulse1405
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.UnaryHalve1349 (cfg scanned flipCfg flipRow flip_cfg marker_iff)
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
open ATG.PaperII.StatusStrip1308 (put put_same iterate_add)
open ATG.PaperII.ThresholdNative1365 (orient)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def row0 (s u v:Nat):Row:=
  if s=0 then ⟨1,[u,v,1,2,2,0]⟩
  else if s=1 then
    if u=2 then ⟨1,[1,v,1,2,2,0]⟩
    else if u=1 then ⟨2,[2,v,1,0,0,0]⟩
    else ⟨3,[u,v,1,0,0,0]⟩
  else if v=2 then ⟨if s=2 then 4 else 5,[u,v,1,1,1,0]⟩
  else ⟨s,[u,v,1,0,0,0]⟩

def row (mir:Bool) (s u v:Nat):Row:=if mir then flipRow (row0 s v u) else row0 s u v

def code (mir:Bool):Code:=⟨4,(List.range 144).map (fun j=>row mir (j/36) (j%9/3) (j%3))⟩

theorem legal (mir:Bool):Legal .search (code mir):=by
  cases mir <;> refine ⟨by decide,by decide,?_⟩
  · have h:(code false).rows.all (rowOK .search 4)=true:=by decide
    exact List.all_eq_true.mp h
  · have h:(code true).rows.all (rowOK .search 4)=true:=by decide
    exact List.all_eq_true.mp h

def C (mir:Bool) (T s h p:Nat) (f:Nat→Nat) (o:Bits):Config:=out (orient mir (cfg T s h p p f (countCell 1))) o

theorem rule_exact (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<4) (hf:f i<3) (hg:g j<3):
    actualRule .search (code mir) F (out (cfg T s h i j f g) o)=row mir s (f i) (g j):=by
  unfold actualRule
  have he:scannedWork .search (out (cfg T s h i j f g) o)=[f i,g j]:=by
    change scannedWork .search (cfg T s h i j f g)=[f i,g j]
    exact scanned T s h i j f g hi hj
  rw [he]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (out (cfg T s h i j f g) o).state (inputSymbol F (out (cfg T s h i j f g) o).inputHead) [f i,g j]=s*36+(inputSymbol F h*9+f i*3+g j):=by
    simp [cfg,out,rowIndex,search_scans,scanCode];omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+f i*3+g j)<144:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+f i*3+g j))/36=s:=by omega
  have hu:(s*36+(inputSymbol F h*9+f i*3+g j))%9/3=f i:=by omega
  have hv:(s*36+(inputSymbol F h*9+f i*3+g j))%3=g j:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hu,hv]

theorem orient_step (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<4) (hf:f i<3) (hg:g j<3):
    step .search (some (code mir)) F (out (orient mir (cfg T s h i j f g)) o)=
      applyRow .search F (out (orient mir (cfg T s h i j f g)) o) (if mir then flipRow (row0 s (f i) (g j)) else row0 s (f i) (g j)):=by
  cases mir
  · simp only [orient,if_false,Bool.false_eq_true]
    rw [step]
    change (if s<4 then _ else _)=_
    rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ hi hj hs hf hg];rfl
  · simp only [orient,if_true,flip_cfg]
    rw [step]
    change (if s<4 then _ else _)=_
    rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ hj hi hs hg hf];rfl

def clear (f:Nat→Nat) (k j:Nat):Nat:=if 0<j∧j≤k then 1 else f j

theorem clear_zero (f:Nat→Nat):clear f 0=f:=by funext j;simp [clear] <;> omega

theorem clear_lt (f:Nat→Nat) (k j:Nat) (hf:∀ a,f a<3):clear f k j<3:=by unfold clear;split <;> simp [hf]

theorem clear_next (f:Nat→Nat) (k:Nat):put (clear f k) (k+1) 1=clear f (k+1):=by
  funext j
  by_cases hj:j=k+1
  · subst j;simp [clear,put]
  · have he:(0<j∧j≤k)↔(0<j∧j≤k+1):=by omega
    simp [clear,put,hj,he]

theorem clear_at (f:Nat→Nat) (k:Nat):clear f k (k+1)=f (k+1):=by simp [clear] <;> omega

theorem start (mir:Bool) (F:Bits) (T h:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 0 h 0 f o)=C mir T 1 h 1 f o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (hf _) (count_lt _ _)]
  rw [show row0 0 (f 0) (countCell 1 0)=⟨1,[f 0,countCell 1 0,1,2,2,0]⟩ by rfl,
    SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem carry_step (mir:Bool) (F:Bits) (T h k:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3) (hk:f (k+1)=2)
    (hT:k+1≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 1 h (k+1) (clear f k) o)=C mir T 1 h (k+2) (clear f (k+1)) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hT hT (by decide) (clear_lt _ _ _ hf) (count_lt _ _),clear_at, hk]
  rw [show row0 1 2 (countCell 1 (k+1))=⟨1,[1,countCell 1 (k+1),1,2,2,0]⟩ by rfl,
    SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT hT,clear_next,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem carry_all (mir:Bool) (F:Bits) (T h k:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3)
    (hk:∀ j<k,f (j+1)=2) (hT:k+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir T 1 h 1 f o) k=C mir T 1 h (k+1) (clear f k) o:=by
  induction k with
  | zero=>simp [iterate,clear_zero]
  | succ k ih=>rw [iterate,ih (fun j hj=>hk j (by omega)) (by omega),carry_step _ _ T h k f o hf (hk k (by omega)) (by omega) hh]

def mid (b:Bool):Nat:=if b then 3 else 2

def exit (b:Bool):Nat:=if b then 5 else 4

def changed (f:Nat→Nat) (k:Nat) (b:Bool):Nat→Nat:=put (clear f k) (k+1) (if b then 0 else 2)

theorem changed_lt (f:Nat→Nat) (k:Nat) (b:Bool) (hf:∀ j,f j<3):∀ j,changed f k b j<3:=by
  intro j;unfold changed put;split
  · cases b <;> decide
  · exact clear_lt _ _ _ hf

theorem resolve (mir b:Bool) (F:Bits) (T h k:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3)
    (hk:f (k+1)=if b then 0 else 1) (hT:k+1≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 1 h (k+1) (clear f k) o)=C mir T (mid b) h k (changed f k b) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hT hT (by decide) (clear_lt _ _ _ hf) (count_lt _ _),clear_at,hk]
  have hr:row0 1 (if b then 0 else 1) (countCell 1 (k+1))=⟨mid b,[if b then 0 else 2,countCell 1 (k+1),1,0,0,0]⟩:=by cases b <;> rfl
  rw [hr,SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT hT,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh,changed]

theorem rewind_step (mir b:Bool) (F:Bits) (T h p:Nat) (g:Nat→Nat) (o:Bits) (hg:∀ j,g j<3)
    (hp:0<p) (hT:p≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T (mid b) h p g o)=C mir T (mid b) h (p-1) g o:=by
  unfold C
  have hs:mid b<4:=by cases b <;> decide
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hT hT hs (hg _) (count_lt _ _)]
  have hv:countCell 1 p≠2:=by rw [ne_eq,marker_iff];omega
  have hr:row0 (mid b) (g p) (countCell 1 p)=⟨mid b,[g p,countCell 1 p,1,0,0,0]⟩:=by cases b <;> simp [mid,row0,hv]
  rw [hr,SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT hT,put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem rewind_all (mir b:Bool) (F:Bits) (T h p k:Nat) (g:Nat→Nat) (o:Bits) (hg:∀ j,g j<3)
    (hk:k≤p) (hT:p≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir T (mid b) h p g o) k=C mir T (mid b) h (p-k) g o:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),rewind_step mir b F T h (p-k) g o hg (by omega) (by omega) hh];congr 1

theorem finish (mir b:Bool) (F:Bits) (T h:Nat) (g:Nat→Nat) (o:Bits) (hg:∀ j,g j<3) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T (mid b) h 0 g o)=C mir T (exit b) h 0 g o:=by
  unfold C
  have hs:mid b<4:=by cases b <;> decide
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) hs (hg _) (count_lt _ _)]
  have hr:row0 (mid b) (g 0) (countCell 1 0)=⟨exit b,[g 0,countCell 1 0,1,1,1,0]⟩:=by cases b <;> rfl
  rw [hr,SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

/-- Exact trajectory on k leading physical binary-one trits, then a
zero bit (b=false) or the blank width sentinel (b=true). -/
theorem run (mir b:Bool) (F:Bits) (T h k:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3)
    (hcarry:∀ j<k,f (j+1)=2) (hk:f (k+1)=if b then 0 else 1) (hT:k+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir T 0 h 0 f o) (2*k+3)=C mir T (exit b) h 0 (changed f k b) o:=by
  let G:=step .search (some (code mir)) F
  have h0:iterate G (C mir T 0 h 0 f o) 1=C mir T 1 h 1 f o:=start mir F T h f o hf hh
  have h1:=carry_all mir F T h k f o hf hcarry hT hh
  have h2:iterate G (C mir T 1 h (k+1) (clear f k) o) 1=C mir T (mid b) h k (changed f k b) o:=resolve mir b F T h k f o hf hk hT hh
  have h3:iterate G (C mir T (mid b) h k (changed f k b) o) k=C mir T (mid b) h 0 (changed f k b) o:=by
    simpa using rewind_all mir b F T h k k (changed f k b) o (changed_lt f k b hf) (Nat.le_refl _) (by omega) hh
  have h4:iterate G (C mir T (mid b) h 0 (changed f k b) o) 1=C mir T (exit b) h 0 (changed f k b) o:=finish mir b F T h (changed f k b) o (changed_lt f k b hf) hh
  change iterate G _ (2*k+3)=_
  rw [show 2*k+3=(((1+k)+1)+k)+1 by omega,iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4]

#print axioms legal
#print axioms run
end ATG.PaperII.BinaryPulse1405
