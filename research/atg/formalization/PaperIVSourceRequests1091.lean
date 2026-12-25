import PaperIVRequestSchedule1091
namespace ATG.PaperIVSourceRequests1091
open ATG.PaperIVRequestSchedule1091 ATG.PaperIVRequestEncode1091
open ATG.PaperIVRawCNF1090 ATG.PaperIVCoordinate1087 ATG.PaperIVPrimeSupply1079
open ATG.PaperIVOddPrimeEnum1090 ATG.PaperIVUnaryPrime1090 ATG.PaperIVUnaryModArith1090

/-- The prime bound is built from actual unary buffers. Its numeric
size is polynomial in the input length, so unary representation is
legitimate here. All large CRT products remain binary. -/
def boundBuffer (n : Nat) : List Unit :=
  let x := List.replicate (n+2) ()
  times (List.replicate 64 ()) (times x x)

theorem boundBuffer_exact (n : Nat) : (boundBuffer n).length=primeBound n := by
  simp [boundBuffer,primeBound,times_length,pow_two,mul_assoc]

/-- Stage count for constructing the unary cutoff by literal copying;
a conservative polynomial charge includes list traversal and copying
the prefix and the 64 copies of the square. -/
def boundCost (n : Nat) := 1024*(n+3)^2

def sourceRequests (xs : List Bool) : ScheduleRun :=
  let parse := strictRawCNF xs
  match parse.1 with
  | none => ⟨[],parse.2+1⟩
  | some r =>
    let q := rawReduction xs
    let primes := enum (boundBuffer r.n)
    let z := schedule q primes.values
    ⟨z.requests,parse.2+rawReductionTicks xs+boundCost r.n+primes.ticks+z.ticks+1⟩

def protocolBudget (L : Nat) :=
  let B := primeBound L
  let Q := 8*L^2+16*L+6
  68*(L+1)^2+600*(L+1)^4+boundCost L+(B*enumBudget B+1)+
    (B+1)*requestBudget B Q+1+1

theorem enumBudget_mono {a b : Nat} (h : a≤b) : enumBudget a≤enumBudget b := by
  unfold enumBudget trialBudget; gcongr

theorem requestBudget_mono {a b Q R : Nat} (h : a≤b) (hq : Q≤R) :
    requestBudget a Q≤requestBudget b R := by
  unfold requestBudget
  have hh := paramBudget_mono h
  omega

theorem boundCost_mono {a b : Nat} (h : a≤b) : boundCost a≤boundCost b := by
  unfold boundCost; gcongr

theorem primeBound_mono {a b : Nat} (h : a≤b) : primeBound a≤primeBound b := by
  unfold primeBound; gcongr

/-- The actual source parser, raw geometric reduction, prime generator
and parameter generator jointly produce exactly the intended finite
query schedule and preserve the concrete searched field parameters.
The cost bound is on explicit list/bit passes, not the native TM clock. -/
theorem sourceRequests_exact (xs : List Bool) :
    let s := sourceRequests xs
    s.requests.length=(requestList xs).length ∧
    (s.requests.filterMap decodeRequest).map (fun r => (r.p,r.query))=requestList xs ∧
    (∀ r∈s.requests.filterMap decodeRequest,paramsValid r) ∧
    (∀ r∈s.requests,r.length≤4*(primeBound xs.length+1)+8*xs.length^2+16*xs.length+6) ∧
    s.ticks≤protocolBudget xs.length := by
  let L := xs.length
  have hparse := (strictRawCNF_exact xs).2
  have hred := rawReduction_polynomial xs
  cases h : (strictRawCNF xs).1 with
  | none =>
    have hd := (strictRawCNF_exact xs).1
    rw [h] at hd
    have hnone : sourceDecode xs=none := hd.symm
    simp [sourceRequests,h,requestList,hnone]
    unfold protocolBudget
    dsimp only
    omega
  | some r =>
    obtain ⟨hn,hlen,hb,_,hI⟩ := strictRawCNF_sound xs r h
    have hd : sourceDecode xs=some ⟨r.n,r.m,fromCodes r.n r.m r.codes hlen hb⟩ := by
      rw [←hI,RawCNF.interp,dif_pos ⟨hlen,hb⟩]
    let B := primeBound r.n
    let P := enum (boundBuffer r.n)
    let q := rawReduction xs
    have hB : B≤primeBound L := primeBound_mono (by omega)
    have hp := enum_exact (boundBuffer r.n) B (by rw [boundBuffer_exact])
    have hproj : P.values.map List.length=oddPrimeList r.n := by
      have hh := hp.1
      rw [boundBuffer_exact] at hh
      exact hh
    have henum : P.ticks≤B*enumBudget B+1 := by
      have hh:=hp.2
      rwa [boundBuffer_exact] at hh
    have hlen' : P.values.length≤B+1 := by
      have he := congrArg List.length hproj
      rw [List.length_map] at he
      have hh := List.length_filter_le (fun p : Nat => decide (p.Prime∧p≠2)) (List.range (B+1))
      rw [List.length_range] at hh
      exact he.le.trans hh
    have hps : ∀ p∈P.values,p.length.Prime ∧ p.length≠2 ∧ p.length≤B := by
      intro p hp'
      have hm : p.length∈P.values.map List.length := List.mem_map.2 ⟨p,hp',rfl⟩
      rw [hproj] at hm
      simp [oddPrimeList] at hm
      exact ⟨hm.2.1,hm.2.2,by dsimp [B]; omega⟩
    obtain ⟨hcount,hreq,hvalid,hsize,ht⟩ := schedule_exact q P.values B hps
    have heq : q=reduction xs := hred.1
    have hq : q.length≤8*L^2+16*L+6 := by rw [heq]; exact reduction_bound_all xs
    have hre : requestList xs=(oddPrimeList r.n).map fun p => (p,reduction xs) := by
      simp [requestList,hd]
    have hcount' : (schedule q P.values).requests.length=(requestList xs).length := by
      rw [hcount,hre,List.length_map,←hproj,List.length_map]
    have hreq' :
        ((schedule q P.values).requests.filterMap decodeRequest).map (fun r => (r.p,r.query)) =
          requestList xs := by
      rw [hreq,hre,←hproj,List.map_map,heq]
      rfl
    have hQ : ∀ z∈(schedule q P.values).requests,
        z.length≤4*(primeBound L+1)+8*L^2+16*L+6 := by
      intro z hz
      have hh := hsize z hz
      omega
    have henum' : P.ticks≤primeBound L*enumBudget (primeBound L)+1 :=
      henum.trans (Nat.add_le_add_right (Nat.mul_le_mul hB (enumBudget_mono hB)) _)
    have ht' : (schedule q P.values).ticks ≤
        (primeBound L+1)*requestBudget (primeBound L) (8*L^2+16*L+6)+1 :=
      ht.trans (Nat.add_le_add_right
        (Nat.mul_le_mul (hlen'.trans (Nat.add_le_add_right hB 1))
          (requestBudget_mono hB hq)) _)
    have hc : boundCost r.n≤boundCost L := boundCost_mono (by omega)
    change (sourceRequests xs).requests.length=_ ∧ _ ∧ _ ∧ _ ∧ _
    unfold sourceRequests
    simp only [h]
    change (schedule q P.values).requests.length=(requestList xs).length ∧
      _ ∧ _ ∧ _ ∧ (strictRawCNF xs).2+rawReductionTicks xs+boundCost r.n+P.ticks+(schedule q P.values).ticks+1≤_
    refine ⟨hcount',hreq',hvalid,hQ,?_⟩
    have hredt := hred.2
    change (strictRawCNF xs).2≤68*(L+1)^2 at hparse
    change rawReductionTicks xs≤600*(L+1)^4 at hredt
    change (strictRawCNF xs).2+rawReductionTicks xs+boundCost r.n+P.ticks+(schedule q P.values).ticks+1≤protocolBudget L
    unfold protocolBudget
    dsimp only
    omega

#print axioms boundBuffer_exact
#print axioms enumBudget_mono
#print axioms requestBudget_mono
#print axioms boundCost_mono
#print axioms primeBound_mono
#print axioms sourceRequests_exact
end ATG.PaperIVSourceRequests1091
