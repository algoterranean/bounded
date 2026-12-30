import FlatRosterCode2447
import RawLegalCode2447
import FormedConcat2445
import LengthBound

/-! Actual formed ConePack roster renderer. A flat row enumerator is
guarded outside its numeric roster index, and malformed rows map to the
legal empty CNF [true]. Uniform bound applies even to out-of-range
indices, as required by the bounded formed concatenation recursion. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVCut
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration
open ATG.C2438 ATG.C2430 G2436 ATG.PaperII.FormedConcat2445 ATG.PaperII Filter
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def flatCount (r:FlatRecipe)(m:Nat):Nat:=(flatBase r m)^r.n
def flatCountTerm (r:FlatRecipe):Term 2:=fixedPowTerm (flatBaseTerm r) r.n

theorem flatCountTerm_exact (r:FlatRecipe)(m i:Nat):
    evalTerm (flatCountTerm r) ![i,seed m]=flatCount r m:=by
  rw [flatCountTerm,fixedPowTerm_exact,flatBaseTerm_exact,flatCount]

def guardedRow (r:FlatRecipe)(legal:Code 1):Term 2:=
  chooseT (leT (succ (.var 0)) (flatCountTerm r))
    (chooseT (.app legal (fun _=>flatRowTerm r)) (flatRowTerm r) one) one

def legalRow (r:FlatRecipe)(m i:Nat):Nat:=
  if i<flatCount r m then
    if (RawParser.parse (evalTerm (flatRowTerm r) ![i,seed m]).bits).isSome
    then evalTerm (flatRowTerm r) ![i,seed m] else 1
  else 1

theorem legalRow_exact (r:FlatRecipe)(legal:Code 1)
    (hl:∀ x,evalCode legal (fun _=>x)≤1 ∧
      (evalCode legal (fun _=>x)=1↔(RawParser.parse x.bits).isSome=true))
    (m i:Nat):
    evalTerm (guardedRow r legal) ![i,seed m]=legalRow r m i:=by
  unfold guardedRow legalRow
  rw [chooseT_value]
  have he:evalTerm (leT (succ (.var 0)) (flatCountTerm r)) ![i,seed m]=(if i<flatCount r m then 1 else 0):=by
    change evalCode leCode _=_
    rw [eval_vec2,le_exact,flatCountTerm_exact]
    rfl
  rw [he]
  change (if (if i<flatCount r m then 1 else 0)=0 then 1 else _) = _
  by_cases hi:i<flatCount r m
  · simp [hi,chooseT_value]
    let a:=evalTerm (flatRowTerm r) ![i,seed m]
    have h:=hl a
    by_cases hp:(RawParser.parse a.bits).isSome=true
    · have he:=h.2.mpr hp
      change (if evalCode legal (fun _=>a)=0 then 1 else a)=_
      simp [he,hp,a]
    · have he:evalCode legal (fun _=>a)=0:=by
        have hb:=h.1
        have hn : evalCode legal (fun _=>a)≠1 := fun hh=>hp (h.2.mp hh)
        omega
      change (if evalCode legal (fun _=>a)=0 then 1 else a)=_
      simp [he,hp,a]
  · simp [hi]

theorem legalRow_legal (r:FlatRecipe)(m i:Nat):
    (RawParser.parse (legalRow r m i).bits).isSome=true:=by
  unfold legalRow
  split
  · split
    · assumption
    · rw [Nat.one_bits]; decide
  · rw [Nat.one_bits]; decide

/-- Size bound for every index, including a malformed or out-of-range
row replaced by the fixed legal one-bit CNF. -/
theorem legalRow_size (r:FlatRecipe):∃ d,∀ m i,(legalRow r m i).size≤(m+2)^d:=by
  obtain ⟨d,hd⟩:=G2436.term_size_bound (flatRowTerm r)
  let e:Nat := (flatDegree r+1)*r.n+1
  refine ⟨e*d+1,fun m i=>?_⟩
  unfold legalRow
  by_cases hi:i<flatCount r m
  · rw [if_pos hi]
    split
    · have hb:2≤(m+2)^e:=by
        unfold e
        rw [Nat.pow_succ]
        have hp:=Nat.pow_pos (show 0<m+2 by omega) (n:=(flatDegree r+1)*r.n)
        exact (by omega : 2≤m+2).trans (Nat.le_mul_of_pos_left _ hp)
      have hm : (seed m).size≤(m+2)^e:=by
        rw [seed_size_exact]
        unfold e
        rw [Nat.pow_succ]
        have hp:=Nat.pow_pos (show 0<m+2 by omega) (n:=(flatDegree r+1)*r.n)
        exact (by omega : m≤m+2).trans (Nat.le_mul_of_pos_left _ hp)
      have hidx:i.size≤(m+2)^e:=
        (size_self_le i).trans ((Nat.le_of_lt hi).trans
          ((flatRow_count_bound r m).trans (Nat.pow_le_pow_right (by omega) (by unfold e;omega))))
      have he := hd ((m+2)^e) hb ![i,seed m] (fun j=>by fin_cases j <;> assumption)
      rw [←Nat.pow_mul] at he
      exact he.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · simp;exact Nat.one_le_pow _ _ (by omega)
  · simp [hi];exact Nat.one_le_pow _ _ (by omega)

/-- markNum of a run of ones of length given by a length clock. -/
def onesT {n:Nat}(clock:Term n):Term n:=subTerm (mul two (sh clock one)) one

theorem mark_ones (k:Nat):markNum (List.replicate k true)=2*2^k-1:=by
  induction k with
  | zero=>decide
  | succ k ih=>
    rw [List.replicate_succ,show markNum (true::List.replicate k true)=2*markNum (List.replicate k true)+1 by rfl,ih,Nat.pow_succ]
    have hp:=Nat.two_pow_pos k
    omega

theorem onesT_exact {n:Nat}(clock:Term n)(x:Args n):
    evalTerm (onesT clock) x=markNum (List.replicate (evalTerm clock x).size true):=by
  rw [onesT,subTerm_exact,mark_ones]
  change 2*2^((evalTerm clock x).size*Nat.size 1)-1=_
  simp

def frameWord (w:Word):Word:=List.replicate w.length true++[false]++w

def frameT {n:Nat}(a:Term n):Term n:=
  appendT (appendT (onesT a) (num 2)) (rawMarkT a)

theorem frameT_exact {n:Nat}(a:Term n)(x:Args n):
    evalTerm (frameT a) x=markNum (frameWord (evalTerm a x).bits):=by
  unfold frameT frameWord
  apply appendT_exact
  · apply appendT_exact
    · rw [onesT_exact,Nat.size_eq_bits_len]
    · rw [num_exact]; rfl
  · exact rawMarkT_exact _ _

/-- Clock lengths, not numeric clock values, are polynomial. -/
def powerClock {n:Nat}(a:Term n):Nat→Term n
  | 0=>one
  | k+1=>mulClock (powerClock a k) a

theorem powerClock_size {n:Nat}(a:Term n)(k:Nat)(x:Args n):
    (evalTerm (powerClock a k) x).size=(evalTerm a x).size^k:=by
  induction k with
  | zero=>simp [powerClock,one,succ,z,evalTerm,evalCode]
  | succ k ih=>rw [powerClock,mulClock_exact,ih,Nat.pow_succ]

def rosterCountClock (r:FlatRecipe):Term 1:=
  let base:=addClock (powerClock (addClock (.var 0) (cClock 2)) (flatDegree r)) one
  powerClock base r.n


theorem rosterCountClock_exact (r:FlatRecipe)(m:Nat):
    (evalTerm (rosterCountClock r) (fun _=>seed m)).size=flatCount r m:=by
  unfold rosterCountClock
  rw [powerClock_size,addClock_exact,powerClock_size,addClock_exact,cClock_exact]
  -- rewrite the exact length of the seed and of constant one
  change (((seed m).size+2)^flatDegree r+(1:Nat).size)^r.n = flatCount r m
  simp [seed_size_exact,flatCount,flatBase]

def rowBoundClock (d:Nat):Term 1 :=
  addClock (mulClock (cClock 2) (powerClock (addClock (.var 0) (cClock 2)) d)) one

theorem rowBoundClock_exact (d m:Nat):
    (evalTerm (rowBoundClock d) (fun _=>seed m)).size=2*(m+2)^d+1:=by
  rw [rowBoundClock,addClock_exact,mulClock_exact,cClock_exact,powerClock_size,addClock_exact,cClock_exact]
  change 2*((seed m).size+2)^d+(1:Nat).size=2*(m+2)^d+1
  simp [seed_size_exact]

def framedRoster (r:FlatRecipe)(m:Nat):List Word:=
  (List.range (flatCount r m)).map (fun i=>(legalRow r m i).bits)

theorem frameStream_exact (R:Nat→Word)(n:Nat):
    rowStream (fun i=>frameWord (R i)) n =
      ((List.range n).map (fun i=>frameWord (R i))).flatten := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [rowStream,ih,List.range_succ,List.map_append,List.flatten_append]
    simp

theorem conePack_frames (L:List Word):ConePack.encode L =
    (L.map frameWord).flatten++List.replicate (L.length+1) true:=by
  induction L with
  | nil=>rfl
  | cons w ws ih=>
    rw [ConePack.encode,RawParser.pairEncode,ih,List.map_cons,List.flatten_cons]
    simp [frameWord,List.append_assoc,List.replicate_succ']

def fullRosterTerm (r:FlatRecipe)(legal:Code 1)(d:Nat):Term 1:=
  let frames:=concatTerm (.compose (frameT (guardedRow r legal))) (rosterCountClock r) (rowBoundClock d)
  appendT frames (onesT (addClock (rosterCountClock r) one))

theorem fullRosterTerm_exact (r:FlatRecipe)(legal:Code 1)(d m:Nat)
    (hl:∀ x,evalCode legal (fun _=>x)≤1 ∧
      (evalCode legal (fun _=>x)=1↔(RawParser.parse x.bits).isSome=true))
    (hb:∀ i,(legalRow r m i).size≤(m+2)^d):
    evalTerm (fullRosterTerm r legal d) (fun _=>seed m)=markNum (ConePack.encode (framedRoster r m)):=by
  unfold fullRosterTerm
  have hframe:∀ j,evalCode (.compose (frameT (guardedRow r legal))) (push j (fun _ : Fin 1=>seed m)) =
      markNum (frameWord (legalRow r m j).bits):=by
    intro j
    change evalTerm (frameT (guardedRow r legal)) _=_
    rw [frameT_exact]
    have he:push j (fun _ : Fin 1=>seed m)=![j,seed m]:=by funext i;fin_cases i <;> rfl
    rw [he,legalRow_exact r legal hl]
  have hsize:∀ j,(frameWord (legalRow r m j).bits).length≤
      (evalTerm (rowBoundClock d) (fun _=>seed m)).size:=by
    intro j
    rw [rowBoundClock_exact]
    simp [frameWord]
    rw [Nat.size_eq_bits_len]
    have h:=hb j;omega
  have hh:=concatTerm_exact (.compose (frameT (guardedRow r legal))) (rosterCountClock r)
    (rowBoundClock d) (fun _=>seed m) (fun j=>frameWord (legalRow r m j).bits) hframe hsize
  rw [rosterCountClock_exact,frameStream_exact] at hh
  have ht:=onesT_exact (addClock (rosterCountClock r) one) (fun _=>seed m)
  rw [addClock_exact,rosterCountClock_exact] at ht
  change _=markNum (List.replicate (flatCount r m+(1:Nat).size) true) at ht
  rw [Nat.size_one] at ht
  rw [conePack_frames]
  apply appendT_exact
  · simpa [framedRoster,List.map_map,Function.comp_def] using hh
  · simpa [framedRoster] using ht

/-- Remove the *extra* A2438 marker; ConePack itself already ends in
a true delimiter. No trailing delimiter of the real roster is lost. -/
def rosterTerm (r:FlatRecipe)(legal:Code 1)(d:Nat):Term 1:=
  let a:=fullRosterTerm r legal d
  lowT (ms a one) a

theorem rosterTerm_bits (r:FlatRecipe)(legal:Code 1)(d m:Nat)
    (hl:∀ x,evalCode legal (fun _=>x)≤1 ∧
      (evalCode legal (fun _=>x)=1↔(RawParser.parse x.bits).isSome=true))
    (hb:∀ i,(legalRow r m i).size≤(m+2)^d):
    (evalTerm (rosterTerm r legal d) (fun _=>seed m)).bits=ConePack.encode (framedRoster r m):=by
  have hh:=fullRosterTerm_exact r legal d m hl hb
  unfold rosterTerm
  rw [lowT_exact]
  change ((evalTerm (fullRosterTerm r legal d) _) %
    2^((evalTerm (fullRosterTerm r legal d) _)/2).size).bits=_
  rw [hh,markClock,markLow]
  apply decode_canon_bits
  cases h:framedRoster r m with
  | nil=>exact PaperI.AdviceGrant.marked_canon []
  | cons w ws=>exact PaperI.AdviceGrant.marked_canon (List.replicate w.length true++[false]++w++ConePack.encode ws)

theorem flat_formed_roster (r:FlatRecipe):
    ∃ c:Code 1,∀ m,(evalCode c (fun _=>seed m)).bits=ConePack.encode (framedRoster r m):=by
  obtain ⟨legal,hl⟩:=rawLegal_formed
  obtain ⟨d,hd⟩:=legalRow_size r
  exact ⟨.compose (rosterTerm r legal d),fun m=>rosterTerm_bits r legal d m hl (hd m)⟩

theorem framedRoster_legal (r:FlatRecipe)(m:Nat)(w:Word)(h:w∈framedRoster r m):
    (RawParser.parse w).isSome=true:=by
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
  exact legalRow_legal r m i

theorem framedRoster_covers (r:FlatRecipe)(m x:Nat)
    (ha:∃ i<flatCount r m,x=evalTerm (flatRowTerm r) ![i,seed m])
    (hl:(RawParser.parse x.bits).isSome=true):
    x.bits∈framedRoster r m:=by
  obtain ⟨i,hi,he⟩:=ha
  apply List.mem_map.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  unfold legalRow
  simp [hi,←he,hl]

/-- Actual formed output sequence, literal decoder and coverage of any
represented legal query. The roster's entry count is fixed externally
by the flattened finite recipe and polynomially bounded in seed length. -/
theorem formed_roster_for_query (U:Ultrafilter Nat) (F:Seq)
    (hF:represented U F)
    (hlegal:∀ᶠ m in (U:Filter Nat),(RawParser.parse (F m).bits).isSome=true):
    ∃ r:FlatRecipe,∃ c:Code 1,
      CoreRep (fun m=>evalCode c (fun _=>seed m)) ∧
      (∀ m,ConePack.decode (evalCode c (fun _=>seed m)).bits=some (framedRoster r m)) ∧
      (∀ m w,w∈framedRoster r m→(RawParser.parse w).isSome=true) ∧
      (∀ᶠ m in (U:Filter Nat),(F m).bits∈framedRoster r m) := by
  obtain ⟨r,hr⟩:=represented_row_coverage U hF
  obtain ⟨c,hc⟩:=flat_formed_roster r
  refine ⟨r,c,CoreRep.formed c (fun _=>seed) (fun _=>CoreRep.seed),?_,framedRoster_legal r,?_⟩
  · intro m
    rw [hc,ConePack.decode_complete]
  · exact (hr.and hlegal).mono (fun m h=>framedRoster_covers r m (F m) h.1 h.2)

#print axioms formed_roster_for_query
#print axioms legalRow_exact
#print axioms legalRow_size
#print axioms frameT_exact
#print axioms rosterCountClock_exact
#print axioms conePack_frames
#print axioms fullRosterTerm_exact
#print axioms rosterTerm_bits
#print axioms flat_formed_roster
#print axioms framedRoster_legal
#print axioms framedRoster_covers

end
end ATG.AdviceNative2431
