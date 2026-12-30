import BranchTape
namespace ATG.PaperII.FixedMachine2734
open ThresholdPad2726 PCMEnum PCMClocked PCMPayload PCMSizeSynthesis PCMNativeCert ConePack
open PCMCheckerWord (encodeCert decodeCert decodeCert_complete)

def branchInput (p F s:Word):Word := encode [p,F,s]
def branchRecord (t:Routine)(p F s:Word):Word :=
  encode [s,encodeCert (decisionProduce t (branchInput p F s))]

/-- Genuine complete deterministic post-guess history; returns actual
yes or no, no accepted-trace-only loophole. -/
def branchHistory (K:Nat)(t:Routine)(p F w:Word):Option Bool := do
  let [s,c]←decode w | none
  if s.length==2*budget K p F+1 then
    let cert←decodeCert c
    decisionCert t (branchInput p F s) cert
  else none

theorem branchHistory_exact (K:Nat)(t:Routine)(p F s:Word)
    (h:s.length=2*budget K p F+1):
    branchHistory K t p F (branchRecord t p F s)=some (decisionValue t (branchInput p F s)) := by
  simp [branchHistory,branchRecord,decode_complete,decodeCert_complete,decisionProduce_exact,
    Bind.bind,Option.bind,h]

theorem branchHistory_sound (K:Nat)(t:Routine)(p F w:Word)(v:Bool)
    (h:branchHistory K t p F w=some v):
    ∃ s,s.length=2*budget K p F+1 ∧ decisionValue t (branchInput p F s)=v := by
  unfold branchHistory at h
  cases hd:decode w with
  | none=>simp [hd,Bind.bind,Option.bind] at h
  | some L=>
    cases L with
    | nil=>simp [hd,Bind.bind,Option.bind] at h
    | cons s L=>
      cases L with
      | nil=>simp [hd,Bind.bind,Option.bind] at h
      | cons c L=>
        cases L with
        | cons a L=>simp [hd,Bind.bind,Option.bind] at h
        | nil=>
          by_cases hs:s.length=2*budget K p F+1
          · cases hc:decodeCert c with
            | none=>simp [hd,hs,hc,Bind.bind,Option.bind] at h
            | some cert=>
              have hv:decisionCert t (branchInput p F s) cert=some v:=by
                simpa [hd,hs,hc,Bind.bind,Option.bind] using h
              exact ⟨s,hs,decisionCert_sound hv⟩
          · simp [hd,hs,Bind.bind,Option.bind] at h

/-- The standard finite core t implements the actual fixed branch test.
This machine identity is supplied by an ordinary FP program compiler;
not assumed for arbitrary malicious t. -/
theorem branch_history_equiv (K:Nat)(r t:Routine)
    (core:∀ p F s,decisionValue t (branchInput p F s)=branchTest K r p F s)
    (p F:Word):
    (∃ w,branchHistory K t p F w=some true) ↔
    ∃ c,c.length≤budget K p F ∧ accepts r p F c=true := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨s,hs,hv⟩:=branchHistory_sound _ _ _ _ _ _ hw
    rw [core] at hv
    exact (branch_iff _ _ _ _).1 ⟨s,hs,hv⟩
  · intro hc
    obtain ⟨s,hs,hv⟩:=(branch_iff _ _ _ _).2 hc
    refine ⟨branchRecord t p F s,?_⟩
    rw [branchHistory_exact _ _ _ _ _ hs,core,hv]

theorem branchInput_length (p F s:Word):
    (branchInput p F s).length=2*(p.length+F.length+s.length)+7 := by
  simp [branchInput,encode_exact];omega

theorem branchRecord_budget (t:Routine)(p F s:Word)(A I D:Nat)
    (hA:t.code.length≤A)(hI:(branchInput p F s).length≤I)(hD:t.degree≤D):
    (branchRecord t p F s).length≤2*(s.length+certBudget A I D)+5 := by
  have hb:=certBudget_bound .decision t.code (branchInput p F s) t.degree A I D hA hI hD
  unfold branchRecord decisionProduce
  rw [encode_exact]
  simp;omega

def branchBudget (A D K B:Nat):Nat :=
  2*((2*B^K+1)+certBudget A (2*(B+(2*B^K+1))+7) D)+5

theorem branchBudget_poly (A D K:Nat):PB (branchBudget A D K):=by
  let s:=fun B=>2*B^K+1
  have hs:PB s:=pb_add (pb_mul (pb_const 2) (pb_pow pb_id K)) (pb_const 1)
  have hI:PB (fun B=>2*(B+s B)+7):=pb_add (pb_mul (pb_const 2) (pb_add pb_id hs)) (pb_const 7)
  exact pb_add (pb_mul (pb_const 2) (pb_add hs (pb_certBudget A D _ hI))) (pb_const 5)

/-- A SINGLE exterior exponent bounds complete histories of every
possible represented legal branch string, not merely YES histories. -/
theorem all_branch_fixed_trace_bound (t:Routine)(K:Nat):
    ∃ J,∀ p F s,s.length=2*budget K p F+1→
      (branchRecord t p F s).length≤(p.length+F.length+2)^J := by
  obtain ⟨J,hJ⟩:=branchBudget_poly t.code.length t.degree K
  refine ⟨J,?_⟩
  intro p F s hs
  let B:=p.length+F.length+2
  have hB:2≤B:=by simp [B]
  change s.length=2*B^K+1 at hs
  have hi:(branchInput p F s).length≤2*(B+(2*B^K+1))+7:=by
    rw [branchInput_length,hs];simp [B];omega
  have hr:=branchRecord_budget t p F s t.code.length _ t.degree (Nat.le_refl _) hi (Nat.le_refl _)
  rw [hs] at hr
  exact Nat.le_trans hr (hJ B hB)

#print axioms branchHistory_exact
#print axioms branchHistory_sound
#print axioms branch_history_equiv
#print axioms branchInput_length
#print axioms branchRecord_budget
#print axioms branchBudget_poly
#print axioms all_branch_fixed_trace_bound
end ATG.PaperII.FixedMachine2734
