import PassLive
/-! Fixed cyclic native controller: two actual joined threshold+halver
blocks. Each positive terminal is redirected to the opposite block;
negative terminals are redirected to a single real native YES. -/
namespace ATG.PaperII.CyclicHalve1374
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.ThresholdNative1365 (C)
open ATG.PaperII.PassLive1374 (ready pass_ready threshold_live positive_live)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def offset (mir:Bool):Nat:=if mir then 9 else 0

def dest (mir:Bool) (s:Nat):Nat:=if s=9 then offset (!mir) else if s=10 then 18 else offset mir+s

def relocate (mir:Bool) (c:Config):Config:={c with state:=dest mir c.state}

def row (mir:Bool) (r:Row):Row:=⟨dest mir r.dest,r.actions⟩

def code:Code:=⟨18,(ThresholdLink1365.code false).rows.map (row false)++(ThresholdLink1365.code true).rows.map (row true)⟩

theorem dest_live (mir:Bool) (s:Nat) (hs:s<9):dest mir s=offset mir+s:=by simp [dest,show s≠9 by omega,show s≠10 by omega]

theorem dest_bound (mir:Bool) (s:Nat) (hs:s≤10):dest mir s≤19:=by
  by_cases e:s=9
  · simp [dest,e,offset];split <;> omega
  · by_cases e':s=10
    · simp [dest,e,e']
    · simp [dest,e,e',offset];split <;> omega

theorem legal:Legal .search code:=by
  have h0:=ThresholdLink1365.legal false
  have h1:=ThresholdLink1365.legal true
  refine ⟨by decide,?_,?_⟩
  · simp [code,h0.2.1,h1.2.1,ThresholdLink1365.q_eq,search_scans]
  · intro r hr
    simp only [code,List.mem_append,List.mem_map] at hr
    rcases hr with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
    · obtain ⟨hd,hl,ha⟩:=(rowOK_iff _ _ _).mp (h0.2.2 _ hr)
      rw [ThresholdLink1365.q_eq] at hd
      exact (rowOK_iff _ _ _).mpr ⟨dest_bound _ _ hd,hl,ha⟩
    · obtain ⟨hd,hl,ha⟩:=(rowOK_iff _ _ _).mp (h1.2.2 _ hr)
      rw [ThresholdLink1365.q_eq] at hd
      exact (rowOK_iff _ _ _).mpr ⟨dest_bound _ _ hd,hl,ha⟩

theorem parse:parseMarked .search (markedCode .search code)=some code:=serialize_exact _ _ legal

theorem actual_rule (mir:Bool) (F:Bits) (c:Config) (hs:c.state<9)
    (hw:∀ a∈scannedWork .search c,a<3):
    actualRule .search code F (relocate mir c)=row mir (actualRule .search (ThresholdLink1365.code mir) F c):=by
  let A:=ThresholdLink1365.code mir
  let j:=rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)
  have hA:=ThresholdLink1365.legal mir
  have hsq:c.state<A.q:=by simpa [A,ThresholdLink1365.q_eq] using hs
  have hj:j<A.rows.length:=by rw [hA.2.1];exact rowIndex_bound _ _ _ _ _ hsq (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hr:rowIndex .search (relocate mir c).state (inputSymbol F (relocate mir c).inputHead) (scannedWork .search (relocate mir c))=offset mir*36+j:=by
    simp [relocate,dest_live mir _ hs,rowIndex,j,scannedWork,search_scans,Nat.add_mul,Nat.add_assoc]
  unfold actualRule
  rw [hr]
  have h0: (ThresholdLink1365.code false).rows.length=324:=by
    rw [(ThresholdLink1365.legal false).2.1,ThresholdLink1365.q_eq];decide
  cases mir
  · change j<(ThresholdLink1365.code false).rows.length at hj
    simp only [offset,if_false,Nat.zero_mul,Nat.zero_add,code,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using hj)]
    rw [show (if false=true then 9 else 0)*36+j=j by simp]
    change ((ThresholdLink1365.code false).rows.map (row false))[j]?.getD _ = row false ((ThresholdLink1365.code false).rows[j]?.getD _)
    simp [List.getElem?_eq_getElem hj]
  · change j<(ThresholdLink1365.code true).rows.length at hj
    change (code.rows.getD (324+j) _) = _
    simp only [code,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [h0]),List.length_map,h0,Nat.add_sub_cancel_left]
    change ((ThresholdLink1365.code true).rows.map (row true))[j]?.getD _ = row true ((ThresholdLink1365.code true).rows[j]?.getD _)
    simp [List.getElem?_eq_getElem hj]

theorem step_reloc (mir:Bool) (F:Bits) (c:Config) (hs:c.state<9)
    (hw:∀ a∈scannedWork .search c,a<3):
    step .search (some code) F (relocate mir c)=relocate mir (step .search (some (ThresholdLink1365.code mir)) F c):=by
  have hs':(relocate mir c).state<code.q:=by
    change dest mir c.state<18
    rw [dest_live _ _ hs];cases mir <;> simp [offset] <;> omega
  have hq:c.state<(ThresholdLink1365.code mir).q:=by simpa [ThresholdLink1365.q_eq] using hs
  simp only [step,hs',hq,if_pos]
  rw [actual_rule mir F c hs hw]
  rfl

theorem iter_inv (mir:Bool) (F:Bits) (c:Config) (T i t:Nat)
    (hi:Inv .search (some (ThresholdLink1365.code mir)) F T i c):
    Inv .search (some (ThresholdLink1365.code mir)) F T (i+t)
      (iterate (step .search (some (ThresholdLink1365.code mir)) F) c t):=by
  induction t with
  | zero=>simpa [iterate] using hi
  | succ t ih=>
    rw [iterate,show i+(t+1)=i+t+1 by omega]
    exact inv_step (serialize_exact _ _ (ThresholdLink1365.legal mir)) ih

theorem iter_reloc (mir:Bool) (F:Bits) (c:Config) (T i t:Nat)
    (hi:Inv .search (some (ThresholdLink1365.code mir)) F T i c)
    (hl:∀ j<t,(iterate (step .search (some (ThresholdLink1365.code mir)) F) c j).state<9):
    iterate (step .search (some code) F) (relocate mir c) t=
      relocate mir (iterate (step .search (some (ThresholdLink1365.code mir)) F) c t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [iterate,ih (fun j hj=>hl j (by omega)),iterate,
      step_reloc _ _ _ (hl t (by omega)) (inv_scanned (iter_inv mir F c T i t hi))]

def start (mir:Bool) (T h n:Nat):Config:=relocate mir (C mir T 0 h 0 n)

def stop (mir:Bool) (T h n:Nat):Config:={C mir T 0 h 0 n with state:=18}

theorem positive (mir:Bool) (F:Bits) (T h n:Nat) (hn:2≤n) (hT:n+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (start mir T h n) (2*n+8)=start (!mir) T h (n/2):=by
  unfold start
  rw [iter_reloc mir F _ T 0 _ (pass_ready mir F T h n 0 hh)
    (fun j hj=>positive_live mir F T h n j hn hT hh hj),ThresholdLink1365.positive mir F T h n 0 hn hT hh (ready mir F T h n 0 hh)]
  cases mir <;> rfl

theorem negative (mir:Bool) (F:Bits) (T h n:Nat) (hn:n<2) (hT:2≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (start mir T h n) 4=stop mir T h n:=by
  unfold start
  rw [iter_reloc mir F _ T 0 _ (pass_ready mir F T h n 0 hh)
    (fun j hj=>threshold_live mir F T h n j hT hh hj),ThresholdLink1365.negative mir F T h n 0 hn hT hh (ready mir F T h n 0 hh)]
  cases mir <;> rfl

def time (n:Nat):Nat:=if h:2≤n then 2*n+8+time (n/2) else 4
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def finalMir (mir:Bool) (n:Nat):Bool:=if h:2≤n then finalMir (!mir) (n/2) else mir
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def finalN (n:Nat):Nat:=if h:2≤n then finalN (n/2) else n
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem run (mir:Bool) (F:Bits) (T h n:Nat) (hT:n+1≤T) (hT2:2≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (start mir T h n) (time n)=stop (finalMir mir n) T h (finalN n):=by
  induction n using Nat.strongRecOn generalizing mir with
  | ind n ih=>
    rw [time,finalMir,finalN]
    by_cases hn:2≤n
    · simp only [dif_pos hn]
      rw [iterate_add,positive mir F T h n hn hT hh]
      exact ih (n/2) (Nat.div_lt_self (by omega) (by decide)) (!mir) (by omega)
    · simp only [dif_neg hn]
      exact negative mir F T h n (by omega) hT2 hh

theorem time_bound (n:Nat):time n≤12*n+4:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    rw [time]
    split
    next hn=>
      have ht:=ih (n/2) (Nat.div_lt_self (by omega) (by decide))
      omega
    next hn=>omega

theorem local_live (mir:Bool) (F:Bits) (T h n j:Nat) (hT:2≤T) (hh:h≤F.length+1)
    (hl:∀ a≤j,(iterate (step .search (some (ThresholdLink1365.code mir)) F) (C mir T 0 h 0 n) a).state<9):
    (iterate (step .search (some code) F) (start mir T h n) j).state<18:=by
  unfold start
  rw [iter_reloc mir F _ T 0 _ (pass_ready mir F T h n 0 hh) (fun k hk=>hl k (by omega))]
  change dest mir (iterate _ _ j).state<18
  rw [dest_live _ _ (hl j (Nat.le_refl _))]
  have hj:=hl j (Nat.le_refl _)
  cases mir <;> simp [offset] <;> omega

theorem live (mir:Bool) (F:Bits) (T h n j:Nat) (hT:n+1≤T) (hT2:2≤T) (hh:h≤F.length+1) (hj:j<time n):
    (iterate (step .search (some code) F) (start mir T h n) j).state<18:=by
  induction n using Nat.strongRecOn generalizing mir j with
  | ind n ih=>
    rw [time] at hj
    by_cases hn:2≤n
    · simp only [dif_pos hn] at hj
      by_cases hp:j<2*n+8
      · exact local_live mir F T h n j hT2 hh (fun a ha=>positive_live mir F T h n a hn hT hh (by omega))
      · let k:=j-(2*n+8)
        have hk:k<time (n/2):=by dsimp [k];omega
        rw [show j=2*n+8+k by dsimp [k];omega,iterate_add,positive mir F T h n hn hT hh]
        exact ih (n/2) (Nat.div_lt_self (by omega) (by decide)) (!mir) k (by omega) hk
    · simp only [dif_neg hn] at hj
      exact local_live mir F T h n j hT2 hh (fun a ha=>threshold_live mir F T h n a hT2 hh (by omega))

theorem first (mir:Bool) (F:Bits) (T h n B:Nat) (hT:n+1≤T) (hT2:2≤T) (hh:h≤F.length+1) (hB:time n≤B):
    firstTerminal (step .search (some code) F) code.q (start mir T h n) B=some (time n):=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨hB,?_,fun j hj=>live mir F T h n j hT hT2 hh hj⟩
  rw [run mir F T h n hT hT2 hh]
  exact Nat.le_refl _

theorem finalN_exact (n:Nat):finalN n=if n=0 then 0 else 1:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    rw [finalN]
    by_cases h:2≤n
    · rw [dif_pos h,ih (n/2) (Nat.div_lt_self (by omega) (by decide))]
      simp [show n/2≠0 by omega,show n≠0 by omega]
    · rw [dif_neg h];by_cases z:n=0 <;> simp [z,show n=0∨n=1 by omega] <;> omega

def control (mir:Bool) (T h n:Nat) (F:Bits):Bool:=
  decide (iterate (step .search (some code) F) (start mir T h n) (time n)=stop (finalMir mir n) T h (finalN n))
example:control false 2 0 0 []=true:=by native_decide
example:control false 2 1 1 [true]=true:=by native_decide
example:control false 4 2 3 [true,false]=true:=by native_decide
example:control false 18 1 17 [false]=true:=by native_decide
example:control true 2 0 0 []=true:=by native_decide
example:control true 2 1 1 [true]=true:=by native_decide
example:control true 4 2 3 [true,false]=true:=by native_decide
example:control true 18 1 17 [false]=true:=by native_decide
#print axioms legal
#print axioms iter_reloc
#print axioms positive
#print axioms negative
#print axioms run
#print axioms time_bound
#print axioms first
#print axioms finalN_exact
end ATG.PaperII.CyclicHalve1374
