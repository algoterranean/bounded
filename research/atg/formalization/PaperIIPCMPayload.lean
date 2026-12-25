import PaperIIPCMExecutable

/-! Real executable fixed-descriptor certificate synthesis. It deliberately
runs actual full clocks; this construction is used only at a fixed spec
and its first-r fixed routines, so there is no uniform exponent claim.
The executable R never calls this producer. -/
namespace ATG.PaperII.PCMPayload
open PaperI.Native PCMEnum PCMClocked PCMNativeCert PCMClockedChecker
open PCMChecker (Payload queryInput)
open PCMCheckerWord (encodePayload)

def produce (k : Kind) (E F : Word) (d : Nat) : Cert :=
  match parseMarked k E,unmark F with
  | some C,some raw =>
    let t := (raw.length+2)^d
    let Z := makeChain (step k (some C) raw) (initial k (some C) t) t
    let w := packTrace k C.q raw.length t (rankRows C.q) (Z.map (encodeWire k C.q raw.length t))
    ⟨List.replicate t true,List.replicate d true,w,ClockRecord.rectangle (base F) (t+1) d⟩
  | _,_ => dummy

theorem produce_fullLast {k E F d C z}
    (hd : 0<d) (h : actualLast k E F d = some (C,z)) :
    fullLast k E F d (produce k E F d) = some (C,z) := by
  unfold actualLast at h
  cases he : parseMarked k E with
  | none => simp [he] at h
  | some C' =>
    cases hf : unmark F with
    | none => simp [he,hf] at h
    | some raw =>
      simp [he,hf,Bind.bind,Option.bind] at h
      obtain ⟨rfl,rfl⟩ := h
      let t := (raw.length+2)^d
      let Z := makeChain (step k (some C') raw) (initial k (some C') t) t
      have hz : checkRows k (some C') raw t Z = true :=
        (checkRows_exact _ _ _ _ _).mpr
          ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
      let w := packTrace k C'.q raw.length t (rankRows C'.q) (Z.map (encodeWire k C'.q raw.length t))
      have hw := checked_packed_roundtrip_valid he hz
      have hm := traceMachine_valid he
      have hF := unmark_exact hf
      have hbase : base F = raw.length+2 := by rw [hF]; simp [base,mark]
      let c : Cert := ⟨List.replicate t true,List.replicate d true,w,
        ClockRecord.rectangle (base F) (t+1) d⟩
      have hprod : produce k E F d = c := by simp [produce,he,hf,c,t,w,Z]
      have ht : tau c = t := by simp [tau,c]
      have hc : exactClock F d c = true := by
        have h := exactClock_complete F d hd w
        simpa [c,t,hbase] using h
      have hwirecheck := hw
      change checkPackedTrace k E (mark raw) t w = true at hwirecheck
      unfold checkPackedTrace at hwirecheck
      rw [unmark_mark,hm] at hwirecheck
      simp only [codeQ] at hwirecheck
      cases hu : unpackTrace k C'.q raw.length t w with
      | none => simp [hu] at hwirecheck
      | some p =>
        obtain ⟨R,ws⟩ := p
        simp only [hu] at hwirecheck
        have hw' : checkWireTrace k E (mark raw) t R ws = true := hwirecheck
        obtain ⟨_,cs,hdec,hsem⟩ := (wireTrace_exact (unmark_mark raw)).mp hw'
        rw [hm] at hdec hsem
        simp only [codeQ] at hdec
        have hcs := (checkRows_exact _ _ _ _ _).mpr hsem
        have heq := checkRows_unique hcs hz
        subst cs
        have hr : checkedRows k E F c = some (C',Z) := by
          rw [hF]
          simp [checkedRows,he,unmark_mark,c,tau,hu,hw',hdec,Bind.bind,Option.bind]
        simp [hprod,fullLast,hc,hr,ht,Z,t,Bind.bind,Option.bind]

def decisionProduce (r : Routine) (F : Word) : Cert :=
  produce .decision r.code F r.degree
def searchProduce (r : Routine) (F : Word) : Cert :=
  produce .search r.code F r.degree

theorem decisionProduce_exact (r : Routine) (F : Word) :
    decisionCert r F (decisionProduce r F) = some (decisionValue r F) := by
  cases he : parseMarked .decision r.code with
  | none => simp [decisionCert,decisionValue,actualLast,he]
  | some C =>
    cases hf : unmark F with
    | none => simp [decisionCert,decisionValue,actualLast,he,hf]
    | some raw =>
      cases hh : actualLast .decision r.code F r.degree with
      | none => simp [actualLast,he,hf] at hh
      | some p =>
        obtain ⟨C,z⟩ := p
        have hc := produce_fullLast (by simp [Routine.degree]) hh
        simp [decisionProduce,decisionCert,he,hf,hc,decisionValue,hh,Bind.bind,Option.bind]

theorem searchProduce_exact (r : Routine) (F : Word) :
    searchCert r F (searchProduce r F) = some (searchValue r F) := by
  cases he : parseMarked .search r.code with
  | none => simp [searchCert,searchValue,actualLast,he]
  | some C =>
    cases hf : unmark F with
    | none => simp [searchCert,searchValue,actualLast,he,hf]
    | some raw =>
      cases hh : actualLast .search r.code F r.degree with
      | none => simp [actualLast,he,hf] at hh
      | some p =>
        obtain ⟨C,z⟩ := p
        have hc := produce_fullLast (by simp [Routine.degree]) hh
        simp [searchProduce,searchCert,he,hf,hc,searchValue,hh,Bind.bind,Option.bind]

def members (r i n : Nat) : List Cert :=
  (List.range n).map fun j => decisionProduce (specAt r).1 (PCMBatch.unaryInput (i+j))

theorem members_exact (r i n : Nat) :
    memberAux r i (members r i n) = some ((List.range n).map (fun j => S r (i+j))) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hh : decisionCert (specAt r).1 (PCMBatch.unaryInput i)
        (decisionProduce (specAt r).1 (PCMBatch.unaryInput i)) = some (S r i) :=
      decisionProduce_exact _ _
    have he : members r i (n+1) =
        decisionProduce (specAt r).1 (PCMBatch.unaryInput i) :: members r (i+1) n := by
      simp [members,List.range_succ_eq_map,Nat.add_left_comm,Nat.add_comm]
    rw [he,memberAux]
    simp [hh,ih,List.range_succ_eq_map,Bind.bind,Option.bind,Nat.add_left_comm,Nat.add_comm]

theorem memberBatch_exact (r m : Nat) :
    memberBatch r m (members r 0 (m+1)) = some ((List.range (m+1)).map (S r)) := by
  have hl : (members r 0 (m+1)).length = m+1 := by simp [members]
  unfold memberBatch
  rw [if_pos hl,members_exact]
  simp

def failures (i n m : Nat) : List Cert :=
  (List.range n).map fun j => searchProduce (routineAt (i+j)) (PCMBatch.unaryInput m)

theorem failures_exact (i n m : Nat) (F : Word)
    (h : ∀ j, j<n → V F (H (i+j) m) = false) :
    failAux m F i (failures i n m) = true := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hh : searchCert (routineAt i) (PCMBatch.unaryInput m)
        (searchProduce (routineAt i) (PCMBatch.unaryInput m)) = some (H i m) :=
      searchProduce_exact _ _
    have he : failures i (n+1) m =
        searchProduce (routineAt i) (PCMBatch.unaryInput m) :: failures (i+1) n m := by
      simp [failures,List.range_succ_eq_map,Nat.add_left_comm,Nat.add_comm]
    rw [he,failAux,hh]
    have hf : V F (H i m) = false := by simpa using h 0 (by omega)
    have ht := ih (i+1) (fun j hj => by
      have h' := h (j+1) (by omega)
      simpa [Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using h')
    simp [hf,ht]

def makePayload (r m : Nat) (F base : Word) : Payload :=
  ⟨List.replicate r true,members r 0 (m+1),
    decisionProduce (specAt r).2.1 (queryInput m F base),failures 0 r m,base⟩

def makeCert (r m : Nat) (F base : Word) : Word :=
  encodePayload (makePayload r m F base)

theorem makeCert_correct (r m : Nat) (F base : Word)
    (hp : PCMExecutable.permit S r m = true)
    (hq : Q r m F base = true)
    (hf : ∀ j, j<r → V F (H j m) = false) :
    PCMExecutable.R m F (makeCert r m F base) = true := by
  have hm := memberBatch_exact r m
  have ha : decisionCert (specAt r).2.1 (queryInput m F base)
      (decisionProduce (specAt r).2.1 (queryInput m F base)) = some (Q r m F base) :=
    decisionProduce_exact _ _
  have hfail : firstFail r m F (failures 0 r m) = true := by
    simp [firstFail,failures]
    simpa [failures] using failures_exact 0 r m F (by simpa using hf)
  have he : ∀ j, j≤m → S r j = ((List.range (m+1)).map (S r))[j]?.getD false := by
    intro j hj
    simp [List.getElem?_range (by omega : j<m+1)]
  have hp' : PCMExecutable.permit (fun _ j => ((List.range (m+1)).map (S r))[j]?.getD false) r m = true := by
    rw [PCMExecutable.permit_exact,←PCMChecker.permit_local_eq PCMLiteralLearner.actualEvents S _ _ _ he,
      ←PCMExecutable.permit_exact]
    exact hp
  simp [makeCert,PCMExecutable.R,PCMCheckerWord.decodePayload_complete,PCMExecutable.checker,
    makePayload,unary,hm,ha,hq,hfail]
  simpa using hp'

#print axioms produce_fullLast
#print axioms decisionProduce_exact
#print axioms searchProduce_exact
#print axioms members_exact
#print axioms memberBatch_exact
#print axioms failures_exact
#print axioms makeCert_correct
end ATG.PaperII.PCMPayload
