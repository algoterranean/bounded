import CanonicalNext
import Complete
import BareBase
namespace D2610
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open D2554.Formed D2554.Literal D2562 D2586 D2602
noncomputable section
set_option maxHeartbeats 3000000

-- Standard no-loss normalization at each actual native source row.
-- Compact instruction width 16|s|, full state row width 28|s|^2.
theorem compact_witness_iff {raw:Nat}{db:List NativeERSound2537.Clause}
    (hp:NativeERSound2537.parseRaw raw.bits=some db)(s:Nat)(hw:2*raw.size+3≤s.size)
    (i p:Nat)(hi:i≤s.size):
    (∃ r < outerBase s,evalCode sourceStep ![i,p,r,s,raw]=1) ↔
    (∃ u < (B s)^4,
      evalCode genRow ![i,p,u,s,raw] < outerBase s ∧
      evalCode sourceStep ![i,p,evalCode genRow ![i,p,u,s,raw],s,raw]=1):=by
  constructor
  · rintro ⟨r,hr,hcheck⟩
    obtain ⟨u,hu,he,h⟩:=accepted_source_generated hp s hw i p r hi hcheck
    exact ⟨u,hu,he ▸ hr,h⟩
  · rintro ⟨u,_,hr,h⟩
    exact ⟨_,hr,h⟩

-- Literal term for compact instruction cap: the clock eight has size 4.
def instrCap {n:Nat}(s:Term n):Term n:=substTerm (fun _ :Fin 1=>s) (quota (frameT (.var 0)) eight)
def instrCapM (M:Structure)(s:M.Carrier):M.Carrier:=
  value M (quota (frameT (.var 0)) eight:Term 1) (fun _=>s)
def genM (M:Structure)(raw s j p u:M.Carrier):M.Carrier:=
  M.func genRow ![j,p,u,s,raw]
def compactWitness (M:Structure)(raw s j p:M.Carrier):Prop:=
  ∃ u:M.Carrier,M.le (sucM M u) (instrCapM M s) ∧
    M.le (sucM M (genM M raw s j p u)) (quotaM M s (oneVal M)) ∧
    acceptM M raw s j p (genM M raw s j p u)

-- Context (j,p,s,raw). The local instruction is the ONLY existential
-- variable. The row checked by sourceStep is the actual formed
-- generated term, not a second independently existentially chosen row.
def genTerm : Term 5:=.app genRow ![.var 1,.var 2,.var 0,.var 3,.var 4]
def compactBody : Form 5:=
  .and (.le (succ (.var 0)) (instrCap (.var 3)))
    (.and (.le (succ genTerm) (qTerm (.var 3) one))
      (.eq (.app sourceStep ![.var 1,.var 2,genTerm,.var 3,.var 4]) one))
def compactForm : Form 4:=.some compactBody

-- Make instruction-cap substitution explicit, avoiding definitional
-- dependence on vector-map reduction.
theorem instrCap_value (M:Structure){n:Nat}(s:Term n)(e:Env M n):
  value M (instrCap s) e=instrCapM M (value M s e):=by
  rw [instrCap,value_subst]
  rfl

theorem compactForm_sem (M:Structure)(j p s raw:M.Carrier):
  Holds M ![j,p,s,raw] compactForm ↔ compactWitness M raw s j p:=by
  change (∃ u:M.Carrier,Holds M (extend u (![j,p,s,raw]:Env M 4)) compactBody) ↔ _
  unfold compactWitness compactBody
  simp only [Holds,suc_value,instrCap_value,quota_value,app5_value,one_value,genTerm,genM,acceptM]
  rfl

def CompactSource (M:Structure)(raw s t:M.Carrier):Prop:=
  ∀ x p:M.Carrier,x≠zeroVal M → M.le (lenM M x) (lenM M t) →
    chain M raw s (halfM M x) p →
    Holds M ![lenM M (halfM M x),p,s,raw] compactForm

theorem compact_to_local (M:Structure)(raw s t:M.Carrier)
    (H:CompactSource M raw s t):LocalSource M raw s t:=by
  intro x p hx hg hc
  obtain ⟨u,_,hr,ok⟩:=(compactForm_sem M _ _ _ _).mp (H x p hx hg hc)
  exact ⟨genM M raw s (lenM M (halfM M x)) p u,hr,ok⟩

theorem compact_source_completion (M:Structure)(A:LiteralRadixLaws M)
    (raw s t:M.Carrier)(H:CompactSource M raw s t)
    (hp:Holds M ![s,raw,t] guardPind):
    ∀ x:M.Carrier,Holds M ![x,s,raw,t] guardTable:=
  source_chain_literal_completion M A raw s t (compact_to_local M raw s t H) hp

#print axioms compact_witness_iff
#print axioms compactForm_sem
#print axioms compact_to_local
#print axioms compact_source_completion
end
end D2610
