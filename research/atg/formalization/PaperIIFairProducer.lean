import PaperIILiteralCandidate
/-! Finite fair-code producer: actual append-only native histories,
committed self-delimiting descriptions, and fixed polynomial source
specialization size. This does not assume that a bounded producer
evaluates every (arbitrarily high-degree) FP routine. Only descriptions
are committed; execution is delayed to the actual native stage. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.FairProducer
open PaperI.Native ATG.PaperII.Loader ATG.PaperII
abbrev Bits := PaperI.Native.Bits

def frame (w : Bits) : Bits := List.replicate w.length true++[false]++w
def frames (l : List Bits) : Bits := (l.map frame).flatten

def readFrame (w : Bits) : Option (Bits×Bits) :=
  match RawParser.readUnaryHeader w with
  | none => none
  | some (n,tail) => if n≤tail.length then some (tail.take n,tail.drop n) else none

theorem readFrame_exact (w a r : Bits) :
    readFrame w=some (a,r) ↔ w=frame a++r := by
  constructor
  · intro h
    unfold readFrame at h
    cases hh:RawParser.readUnaryHeader w with
    | none => simp [hh] at h
    | some z =>
      rcases z with ⟨n,t⟩
      rw [hh] at h
      change (if n≤t.length then some (t.take n,t.drop n) else none)=some (a,r) at h
      split at h
      · rename_i hn
        have hp:=Option.some.inj h
        have ha:t.take n=a:=congrArg Prod.fst hp
        have hr:t.drop n=r:=congrArg Prod.snd hp
        have hl:a.length=n:=by rw [←ha,List.length_take,Nat.min_eq_left hn]
        have hw: w=List.replicate n true++[false]++t := (RawParser.readUnaryHeader_iff _ _ _).mp hh
        rw [hw,frame,hl,←ha,←hr,List.append_assoc,List.append_assoc,List.take_append_drop]
        rw [List.append_assoc]
      · contradiction
  · intro h
    subst w
    unfold readFrame frame
    rw [List.append_assoc,List.append_assoc,
      (RawParser.readUnaryHeader_iff _ a.length (a++r)).mpr (by simp [List.append_assoc])]
    simp

def committedFuel : Nat→Bits→List Bits
  | 0,_ => []
  | n+1,w =>
    match readFrame w with
    | none => []
    | some (a,r) => a::committedFuel n r
def committed (w : Bits) : List Bits := committedFuel (w.length+1) w

theorem frames_cons (a : Bits) (l : List Bits) : frames (a::l)=frame a++frames l := rfl

theorem frame_length (a : Bits) : (frame a).length=2*a.length+1 := by simp [frame]; omega

theorem frames_length (l : List Bits) : (frames l).length=2*(l.map List.length).sum+l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [frames_cons,List.length_append,frame_length,ih]
    simp; omega

/-- Every complete committed prefix remains represented when arbitrary
unparsed suffix bits follow it (even an incomplete next frame). -/
theorem prefix_committed (l : List Bits) (r : Bits) (n : Nat) :
    committedFuel (l.length+n) (frames l++r)=l++committedFuel n r := by
  induction l with
  | nil => simp [frames]
  | cons a l ih =>
    rw [List.length_cons,show l.length+1+n=(l.length+n)+1 by omega,frames_cons,List.append_assoc,
      committedFuel,(readFrame_exact _ _ _).mpr rfl]
    change a::committedFuel (l.length+n) (frames l++r)=_
    rw [ih,List.cons_append]

theorem committed_bound (n : Nat) (w : Bits) :
    (frames (committedFuel n w)).length≤w.length := by
  induction n generalizing w with
  | zero => simp [committedFuel,frames]
  | succ n ih =>
    unfold committedFuel
    cases he:readFrame w with
    | none => simp [frames]
    | some z =>
      rcases z with ⟨a,r⟩
      have hw: w=frame a++r := (readFrame_exact _ _ _).mp he
      rw [frames_cons,hw,List.length_append,List.length_append]
      exact Nat.add_le_add_left (ih r) _

theorem committed_payload_bound (w : Bits) :
    ((committed w).map List.length).sum≤w.length ∧ (committed w).length≤w.length := by
  have h:=committed_bound (w.length+1) w
  rw [←show committed w=committedFuel (w.length+1) w from rfl,frames_length] at h
  omega

theorem committed_prefix (l : List Bits) (w : Bits) (r : Bits) (h:w=frames l++r) :
    ∃ s, committed w=l++s := by
  have hl : l.length≤w.length+1 := by rw [h,List.length_append,frames_length]; omega
  let n:=w.length+1-l.length
  have hn:l.length+n=w.length+1:=by dsimp [n]; omega
  unfold committed
  rw [←hn,h,prefix_committed]
  exact ⟨_,rfl⟩

def iterate (f : Config→Config) (c : Config) : Nat→Config
  | 0 => c
  | n+1 => f (iterate f c n)

theorem iterate_step (f : Config→Config) (c : Config) (n : Nat) :
    iterate f (f c) n=f (iterate f c n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate,ih]

theorem iterate_chain (f : Config→Config) (c : Config) (n : Nat) :
    iterate f c n=(makeChain f c n).getD n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [iterate,←iterate_step f c n,ih]
    change (makeChain f (f c) n).getD n (f c)=(makeChain f (f c) n).getD n c
    rw [makeChain_getD_at _ _ c _ _ (Nat.le_refl _)]

def producerOut (P : Code) (T n : Nat) : Bits :=
  (iterate (step .search (some P) []) (initial .search (some P) T) n).output

theorem producer_out_actual (P : Code) (T n : Nat) :
    producerOut P T n=
      ((makeChain (step .search (some P) []) (initial .search (some P) T) n).getD n
        (initial .search (some P) T)).output := by
  unfold producerOut
  rw [iterate_chain]

theorem producer_step (P : Code) (T n : Nat) :
    ∃ s, s.length≤1 ∧ producerOut P T (n+1)=producerOut P T n++s :=
  step_append_only .search (some P) [] _

theorem producer_len (P : Code) (T n : Nat) : (producerOut P T n).length≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨s,hs,he⟩:=producer_step P T n
    rw [he,List.length_append]; omega

theorem producer_prefix (P : Code) (T n m : Nat) :
    ∃ s,producerOut P T (n+m)=producerOut P T n++s := by
  induction m with
  | zero => exact ⟨[],by simp⟩
  | succ m ih =>
    obtain ⟨a,ha⟩:=ih
    obtain ⟨b,_,hb⟩:=producer_step P T (n+m)
    exact ⟨a++b,by rw [show n+(m+1)=n+m+1 by omega,hb,ha,List.append_assoc]⟩

theorem committed_actual_bounds (P : Code) (T n : Nat) :
    let l:=committed (producerOut P T n)
    (l.map List.length).sum≤n ∧ l.length≤n := by
  intro l
  have h:=committed_payload_bound (producerOut P T n)
  have hlen:=producer_len P T n
  exact ⟨Nat.le_trans h.1 hlen,Nat.le_trans h.2 hlen⟩

/-- If a genuine producer has emitted a complete finite description list
by time t, every later budget includes that exact list as a prefix.
No source routine is evaluated to prove this. -/
theorem actual_fair_prefix (P : Code) (T t n : Nat) (l : List Bits) (r : Bits)
    (ht:t≤n) (h:producerOut P T t=frames l++r) :
    ∃ suffix, committed (producerOut P T n)=l++suffix := by
  obtain ⟨s,hs⟩:=producer_prefix P T t (n-t)
  rw [show t+(n-t)=n by omega,h,List.append_assoc] at hs
  exact committed_prefix l _ _ hs

/-- Increasing a finite tape horizon only appends physical blank cells.
Before the old horizon expires, every actual head remains in the old
tape rectangle, so its exact chronology is independent of this padding. -/
def pad (c : Config) (extra : Nat) : Config :=
  {c with workCells:=c.workCells.map (fun xs=>xs++List.replicate extra 0)}

theorem rep_cat (a b : Nat) :
    (List.replicate a (0:Nat))++List.replicate b 0=List.replicate (a+b) 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append,ih,show a+1+b=(a+b)+1 by omega,List.replicate_succ]

theorem pad_initial (k : Kind) (P : Code) (T extra : Nat) :
    pad (initial k (some P) T) extra=initial k (some P) (T+extra) := by
  simp [pad,initial,List.map_replicate,show T+1+extra=T+extra+1 by omega]

theorem pad_cell (c : Config) (extra j : Nat) (hj:j<c.workCells.length) :
    (pad c extra).workCells.getD j []=c.workCells.getD j []++List.replicate extra 0 := by
  simp [pad,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (by simpa using hj : j<(c.workCells.map (fun xs=>xs++List.replicate extra 0)).length)]

theorem pad_scan (k : Kind) (P : Code) (F : Bits) (T i extra : Nat) (c : Config)
    (hi:PaperI.Native.Inv k (some P) F T i c) (ht:i≤T) :
    scannedWork k (pad c extra)=scannedWork k c := by
  unfold scannedWork
  apply List.map_congr_left
  intro j hj
  have hjt:=List.mem_range.mp hj
  obtain ⟨_,_,hh,hb,hc,hval,_⟩:=hi
  have hjc:j<c.workCells.length:=by omega
  have hjh:j<c.workHeads.length:=by omega
  have hhead:=hb (c.workHeads.getD j 0) (getD_mem hjh)
  have hcell: (c.workCells.getD j []).length=T+1 := (hval _ (getD_mem hjc)).1
  have hlt:c.workHeads.getD j 0<(c.workCells.getD j []).length:=by omega
  rw [pad_cell c extra j hjc]
  change (c.workCells.getD j []++List.replicate extra 0).getD (c.workHeads.getD j 0) 0 = _
  have hlt':c.workHeads[j]?.getD 0<(c.workCells[j]?.getD []).length:=by simpa only [List.getD_eq_getElem?_getD] using hlt
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hlt']

theorem pad_apply (k : Kind) (P : Code) (F : Bits) (T i extra : Nat) (c : Config) (r : Row)
    (hi:PaperI.Native.Inv k (some P) F T i c) (ht:i≤T) :
    applyRow k F (pad c extra) r=pad (applyRow k F c r) extra := by
  simp only [applyRow,pad]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  have hjt:=List.mem_range.mp hj
  obtain ⟨_,_,hh,hb,hc,hval,_⟩:=hi
  have hjc:j<c.workCells.length:=by omega
  have hjh:j<c.workHeads.length:=by omega
  have hhead:=hb (c.workHeads.getD j 0) (getD_mem hjh)
  have hcell:(c.workCells.getD j []).length=T+1:=(hval _ (getD_mem hjc)).1
  have hlt:c.workHeads.getD j 0<(c.workCells.getD j []).length:=by omega
  change ((pad c extra).workCells.getD j []).set (c.workHeads.getD j 0) (r.actions.getD j 0)=_
  rw [pad_cell c extra j hjc,List.set_append_left _ _ hlt]
  rfl

theorem pad_step (k : Kind) (P : Code) (F : Bits) (T i extra : Nat) (c : Config)
    (hi:PaperI.Native.Inv k (some P) F T i c) (ht:i≤T) :
    step k (some P) F (pad c extra)=pad (step k (some P) F c) extra := by
  by_cases hs:c.state<P.q
  · have hsp:(pad c extra).state<P.q:=hs
    simp only [step,hs,hsp,if_pos]
    have he:actualRule k P F (pad c extra)=actualRule k P F c:=by
      unfold actualRule
      rw [pad_scan k P F T i extra c hi ht]
      rfl
    rw [he,pad_apply k P F T i extra c _ hi ht]
  · have hsp:¬(pad c extra).state<P.q:=hs
    simp only [step,hs,hsp,if_false]

theorem iterate_inv (k : Kind) (P : Code) (F : Bits) (T n : Nat)
    (hp : parseMarked k (markedCode k P)=some P) :
    PaperI.Native.Inv k (some P) F T n (iterate (step k (some P) F) (initial k (some P) T) n) := by
  induction n with
  | zero => exact initial_inv _ _ _ _
  | succ n ih => exact inv_step hp ih

theorem pad_iterate (k : Kind) (P : Code) (F : Bits) (T extra n : Nat)
    (hp : parseMarked k (markedCode k P)=some P) (hn:n≤T) :
    iterate (step k (some P) F) (initial k (some P) (T+extra)) n=
      pad (iterate (step k (some P) F) (initial k (some P) T) n) extra := by
  induction n with
  | zero => exact (pad_initial k P T extra).symm
  | succ n ih =>
    rw [iterate,iterate,ih (by omega),pad_step k P F T n extra _
      (iterate_inv k P F T n hp) (by omega)]

/-- A producer at its own finite horizon n gives the same prefix as any
larger actual horizon. This closes an important varying-budget detail. -/
theorem producer_horizon (P : Code) (T extra n : Nat)
    (hp : parseMarked .search (markedCode .search P)=some P) (hn:n≤T) :
    producerOut P (T+extra) n=producerOut P T n := by
  unfold producerOut
  rw [pad_iterate .search P [] T extra n hp hn]
  rfl

theorem fair_varying_horizon (P : Code) (t n : Nat) (l : List Bits) (r : Bits)
    (hp : parseMarked .search (markedCode .search P)=some P)
    (ht:t≤n) (h:producerOut P t t=frames l++r) :
    ∃ suffix,committed (producerOut P n n)=l++suffix := by
  have hh:=producer_horizon P t (n-t) t hp (Nat.le_refl _)
  rw [show t+(n-t)=n by omega,h] at hh
  exact actual_fair_prefix P n t n l r ht hh

#print axioms rep_cat
#print axioms pad_initial
#print axioms pad_cell
#print axioms pad_scan
#print axioms pad_apply
#print axioms pad_step
#print axioms iterate_inv
#print axioms pad_iterate
#print axioms producer_horizon
#print axioms fair_varying_horizon

/-- Parse only complete legal native decision descriptions. Malformed
frames are ignored rather than interpreted as programs. -/
def sources (l : List Bits) : List Code := l.filterMap (parseMarked .decision)

theorem parsed_legal (w : Bits) (C : Code) (h:parseMarked .decision w=some C) :
    Legal .decision C := by
  obtain ⟨body,hs,hq,hl,hr,ha⟩:=parseMarked_exact h
  refine ⟨hq,?_,ha⟩
  rw [hr]
  simp [bodyRows]

theorem sources_legal (l : List Bits) : ∀ C∈sources l, Legal .decision C := by
  intro C h
  obtain ⟨w,hw,hp⟩ := List.mem_filterMap.mp h
  exact parsed_legal w C hp

theorem sources_append (l r : List Bits) : sources (l++r)=sources l++sources r := by
  simp [sources,List.filterMap_append]

theorem sources_states (l : List Bits) :
    ((sources l).map Code.q).sum≤(l.map List.length).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons w l ih =>
    unfold sources at *
    rw [List.filterMap_cons]
    cases h:parseMarked .decision w with
    | none =>
      simp
      omega
    | some C =>
      have hq:=parseMarked_length h
      simp
      omega

def specialized (x : Bits) (l : List Bits) : List Code :=
  (sources l).map (fun C=>FixedInput.code C x)

theorem specialized_legal (x : Bits) (l : List Bits) :
    ∀ C∈specialized x l,Legal .decision C := by
  intro C hc
  obtain ⟨D,hd,rfl⟩:=List.mem_map.mp hc
  exact FixedInput.code_legal D x (sources_legal l D hd)

theorem specialized_append (x : Bits) (l r : List Bits) :
    specialized x (l++r)=specialized x l++specialized x r := by
  simp [specialized,sources_append]

theorem specialized_state_sum (x : Bits) (l : List Bits) :
    ((specialized x l).map Code.q).sum=((sources l).map Code.q).sum*(x.length+2) := by
  unfold specialized
  have hh (cs : List Code) : ((cs.map (fun C=>FixedInput.code C x)).map Code.q).sum=
      (cs.map Code.q).sum*(x.length+2) := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      change c.q*(x.length+2)+(cs.map Code.q).sum*(x.length+2)=_
      rw [Nat.add_mul]
  exact hh _

/-- Fixed polynomial total number of source-product states from an
actual m-step fair description producer, with no bound on their runtime
exponents or on their eventual actual output lengths. -/
theorem actual_specialized_size (P : Code) (m : Nat) (x : Bits) :
    ((specialized x (committed (producerOut P m m))).map Code.q).sum≤m*(x.length+2) := by
  rw [specialized_state_sum]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (sources_states _) (committed_actual_bounds P m m).1)

theorem actual_specialized_prefix (P : Code) (t n : Nat) (x : Bits) (l : List Bits) (r : Bits)
    (hp:parseMarked .search (markedCode .search P)=some P)
    (ht:t≤n) (h:producerOut P t t=frames l++r) :
    ∃ suffix,specialized x (committed (producerOut P n n))=specialized x l++suffix := by
  obtain ⟨s,hs⟩:=fair_varying_horizon P t n l r hp ht h
  rw [hs,specialized_append]
  exact ⟨_,rfl⟩

theorem legal_word_bound (C : Code) (h:Legal .decision C) :
    (markedCode .decision C).length≤C.q+2+972*C.q*(C.q+24) := by
  rw [serialize_length _ _ h,decision_scans,rowWidth]
  change C.q+2+C.q*972*(width C.q+22)≤_
  have hw:width C.q≤C.q+2:=by
    have := Nat.log2_le_self (C.q+1); unfold width; omega
  rw [Nat.mul_comm C.q 972]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem list_word_budget (cs : List Code) (h:∀ C∈cs,Legal .decision C) :
    ((cs.map (markedCode .decision)).map List.length).sum≤
      3*(cs.map Code.q).sum+972*(cs.map Code.q).sum*((cs.map Code.q).sum+24) := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have hc:=h c (by simp)
    have hz:=legal_word_bound c hc
    have hp:=hc.1
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    let s:=(cs.map Code.q).sum
    have hsplit:(c.q+s)*(c.q+s+24)≥c.q*(c.q+24)+s*(s+24):=by
      simp only [Nat.add_mul,Nat.mul_add]; omega
    simp only [List.map_cons,List.sum_cons]
    change (markedCode .decision c).length+((cs.map (markedCode .decision)).map List.length).sum≤
      3*(c.q+s)+972*(c.q+s)*(c.q+s+24)
    rw [Nat.mul_assoc 972]
    rw [Nat.mul_assoc 972] at hz ht
    change ((cs.map (markedCode .decision)).map List.length).sum≤3*s+972*(s*(s+24)) at ht
    omega

/-- Actual committed source descriptions at m steps produce a list of
serialized legal state products with one fixed polynomial size bound. -/
theorem actual_specialized_word_size (P : Code) (m : Nat) (x : Bits) :
    let B:=m*(x.length+2)
    (((specialized x (committed (producerOut P m m))).map (markedCode .decision)).map List.length).sum
      ≤3*B+972*B*(B+24) := by
  intro B
  let cs:=specialized x (committed (producerOut P m m))
  let s:=(cs.map Code.q).sum
  have hs:s≤B:=actual_specialized_size P m x
  have h:=list_word_budget cs (specialized_legal x _)
  have hmul:=Nat.mul_le_mul hs (show s+24≤B+24 by omega)
  rw [Nat.mul_assoc 972] at h ⊢
  change (((cs.map (markedCode .decision)).map List.length).sum)≤3*s+972*(s*(s+24)) at h
  change (((cs.map (markedCode .decision)).map List.length).sum)≤3*B+972*(B*(B+24))
  omega

#print axioms legal_word_bound
#print axioms list_word_budget
#print axioms actual_specialized_word_size

#print axioms parsed_legal
#print axioms sources_legal
#print axioms sources_append
#print axioms sources_states
#print axioms specialized_legal
#print axioms specialized_append
#print axioms specialized_state_sum
#print axioms actual_specialized_size
#print axioms actual_specialized_prefix

#print axioms readFrame_exact
#print axioms frames_cons
#print axioms frame_length
#print axioms frames_length
#print axioms prefix_committed
#print axioms committed_bound
#print axioms committed_payload_bound
#print axioms committed_prefix
#print axioms iterate_step
#print axioms iterate_chain
#print axioms producer_out_actual
#print axioms producer_step
#print axioms producer_len
#print axioms producer_prefix
#print axioms committed_actual_bounds
#print axioms actual_fair_prefix
end ATG.PaperII.FairProducer
