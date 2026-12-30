import ThresholdPad
import PaperIIPCMSizeSynthesis
namespace ATG.PaperII.ThresholdPad2726

open PCMEnum PCMNativeCert PCMClocked PCMPayload PCMSizeSynthesis ConePack
open PCMCheckerWord (encodeCert decodeCert decodeCert_complete)

def input (p F q:Word):Word := encode [p,F,q]

/-- Full literal acceptance record contains proof and actual complete
fixed-degree decision trace, including padded clock rectangle. -/
def record (r:Routine)(p F q:Word):Word :=
  encode [q,encodeCert (decisionProduce r (input p F q))]

def accepts (r:Routine)(p F w:Word):Bool :=
  (do
    let [q,c]←decode w | none
    let cert←decodeCert c
    decisionCert r (input p F q) cert).getD false

theorem record_complete (r:Routine)(p F q:Word):
    accepts r p F (record r p F q)=decisionValue r (input p F q) := by
  simp [accepts,record,decode_complete,decodeCert_complete,decisionProduce_exact,
    Bind.bind,Option.bind]

theorem accepts_sound (r:Routine)(p F w:Word)(h:accepts r p F w=true):
    ∃ q,decisionValue r (input p F q)=true := by
  unfold accepts at h
  cases hd:decode w with
  | none=>simp [hd,Bind.bind,Option.bind] at h
  | some L=>
    cases L with
    | nil=>simp [hd,Bind.bind,Option.bind] at h
    | cons q L=>
      cases L with
      | nil=>simp [hd,Bind.bind,Option.bind] at h
      | cons c L=>
        cases L with
        | cons a L=>simp [hd,Bind.bind,Option.bind] at h
        | nil=>
          cases hc:decodeCert c with
          | none=>simp [hd,hc,Bind.bind,Option.bind] at h
          | some cert=>
            cases ha:decisionCert r (input p F q) cert with
            | none=>simp [hd,hc,ha,Bind.bind,Option.bind] at h
            | some b=>
              have hb:b=true:=by simpa [hd,hc,ha,Bind.bind,Option.bind] using h
              exact ⟨q,(decisionCert_sound ha).trans hb⟩

theorem input_length (p F q:Word):
    (input p F q).length=2*(p.length+F.length+q.length)+7:=by
  simp [input,encode_exact]
  omega

theorem record_budget (r:Routine)(p F q:Word)(A I D:Nat)
    (hA:r.code.length≤A)(hI:(input p F q).length≤I)(hD:r.degree≤D):
    (record r p F q).length ≤ 2*(q.length+certBudget A I D)+5 := by
  have h:=certBudget_bound .decision r.code (input p F q) r.degree A I D hA hI hD
  unfold record decisionProduce
  rw [encode_exact]
  simp
  omega

def Unsat (F:Word):Prop := ∀ w, RawParser.verify F w=false

theorem padded_unsat (p:Word)(f:CNF)(h:Unsat (encodeCNF f)):
    Unsat (rawPad p (encodeCNF f)) := by
  intro a
  cases hv:RawParser.verify (rawPad p (encodeCNF f)) a
  · rfl
  · obtain ⟨w,hw,g,hg,hs⟩:=(RawParser.verify_iff _ _).mp hv
    rw [←hg] at hv
    -- The raw witness representation is the actual marked encoding.
    rw [←hw] at hv
    have hv':RawParser.verify (rawPad p (encodeCNF f)) (w++[true])=true:=by
      rw [hg] at hv;exact hv
    have hh:=rawPad_project p f w hv'
    rw [h] at hh
    contradiction

theorem padded_checker_sound
    (EF:Word→Word→Bool)(global:∀ F q w,EF F q=true→RawParser.verify F w=false)
    (r:Routine)(hr:∀ p F q, decisionValue r (input p F q)=EF (rawPad p F) q)
    (p:Word)(f:CNF)(c:Word)(h:accepts r p (encodeCNF f) c=true):
    Unsat (encodeCNF f) := by
  obtain ⟨q,hq⟩:=accepts_sound _ _ _ _ h
  rw [hr] at hq
  intro a
  cases ha:RawParser.verify (encodeCNF f) a
  · rfl
  · obtain ⟨w,hw,g,hg,hs⟩:=(RawParser.verify_iff _ _).mp ha
    rw [←hw] at ha
    have hv:=rawPad_lift p f w ha
    rw [global _ _ _ hq] at hv
    contradiction

/-- At a represented threshold parameter p, an eventual proof-size bound
on literal legal raws provides a certificate to *every* initial raw,
with the entire original physical decision trace charged. This abstract
adapter deliberately retains the actual source proof-checker semantics
as a named hypothesis; prior ordinary EF proof and fixed TM compiler
supply it externally. -/
theorem padded_checker_complete
    (EF:Word→Word→Bool)(r:Routine)
    (hr:∀ p F q, decisionValue r (input p F q)=EF (rawPad p F) q)
    (p:Word)(k:Nat)
    (threshold:∀ g:CNF,p.length≤(encodeCNF g).length→Unsat (encodeCNF g)→
      ∃ q,EF (encodeCNF g) q=true ∧ q.length≤((encodeCNF g).length+2)^k)
    (f:CNF)(hf:Unsat (encodeCNF f)):
    ∃ q, accepts r p (encodeCNF f) (record r p (encodeCNF f) q)=true ∧
      q.length≤((encodeCNF f).length+24*(p.length+1)+2)^k ∧
      (record r p (encodeCNF f) q).length≤
        2*(q.length+certBudget r.code.length
          (2*(p.length+(encodeCNF f).length+q.length)+7) r.degree)+5 := by
  have hN:=rawPad_threshold p f
  have huu:=padded_unsat p f hf
  simp only [rawPad,RawParser.parse_complete,Option.getD_some] at hN huu
  obtain ⟨q,hq,hsize⟩:=threshold (pad f p.length) hN huu
  refine ⟨q,?_,?_,?_⟩
  · rw [record_complete,hr]
    simpa [rawPad,RawParser.parse_complete] using hq
  · rwa [pad_length] at hsize
  · apply record_budget
    · exact Nat.le_refl _
    · rw [input_length]; exact Nat.le_refl _
    · exact Nat.le_refl _

#print axioms record_complete
#print axioms accepts_sound
#print axioms input_length
#print axioms record_budget
#print axioms padded_unsat
#print axioms padded_checker_sound
#print axioms padded_checker_complete
end ATG.PaperII.ThresholdPad2726
