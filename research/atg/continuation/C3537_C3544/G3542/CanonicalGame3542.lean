import GameShape3542
import PaperIStandardClocked
import PaperIStandardUDec

namespace G3510
open G3494 ATG.TwoSorted ATG.StandardV0 ATG.BinaryPVConcreteBridge
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.BinaryPVCut ATG.GuardedPrefixTruthTable
open PaperI.ActualDecisionSyntax PaperI.RankFormula PaperI.Native
open PaperI.NativeFormula PaperI.TerminalFormula PaperI.LiveProof PaperI.TransitionProof
open PaperI.PrefixStandard PaperI.StandardUDec PaperI.StandardClocked PaperI.AdviceGrant
open ATGPaperIIIV0Arith
noncomputable section
set_option maxHeartbeats 4000000

def legalLead (l:Lead):Prop:=1≤l.D.size ∧
    Eval stdCanonical (fun i=>if i=0 then l.Q0.size else l.B0.size)
      (fun i=>if i=0 then stdStr l.E else stdStr l.R) (staticFormula .decision)

def realChallenge (c:Challenge):Prop:=MarkedI stdCanonical (stdStr c.F)∧c.w.size≤c.F.size+1

def realReply (l:Lead)(c:Challenge)(r:Reply):Prop:=
  Eval stdCanonical
    (nRec stdCanonical l.D.size r.T.size r.Q.size r.B.size r.N.size (fun _=>l.D.size))
    (sRec stdCanonical (stdStr l.E) (stdStr c.F) (stdStr c.w) (stdStr r.Z) (stdStr r.K) (stdStr r.a) (fun _=>stdStr l.E))
    signedMatrix

theorem game_components (l:Lead)(c:Challenge)(r:Reply):
    Game l c r↔legalLead l∧(realChallenge c → realReply l c r):=by
  rw [game_exact,flatMatrix_exact stdCanonical std_satisfies_V0]
  unfold legalLead realChallenge realReply
  have hs (w:Nat):(stdCanonical.length (stdStr w))=w.size:=Nat.size_eq_bits_len _
  rw [hs,hs]
  exact and_assoc.symm

theorem legalLead_valid (l:Lead)(h:legalLead l):ValidDecCodeI stdCanonical (stdStr l.E):=
  ⟨l.Q0.size,l.B0.size,stdStr l.R,h.2⟩

theorem game_legal_replace (l l':Lead)(c:Challenge)(r:Reply)
    (hl:legalLead l)(hl':legalLead l')(he:l.E=l'.E)(hd:l.D.size=l'.D.size):
    Game l c r↔Game l' c r:=by
  rw [game_components,game_components]
  have hr:realReply l c r↔realReply l' c r:=by unfold realReply;rw [he,hd]
  exact ⟨fun h=>⟨hl',fun hc=>hr.mp (h.2 hc)⟩,fun h=>⟨hl,fun hc=>hr.mpr (h.2 hc)⟩⟩

def lengthCarrier:Nat→Nat
 | 0=>0
 | k+1=>2^k

theorem lengthCarrier_size (k:Nat):(lengthCarrier k).size=k:=by
  cases k with
  | zero=>exact Nat.size_zero
  | succ k=>simp [lengthCarrier,Nat.size_pow]

-- Static witnesses are computed from the standard actual parsed code.
-- The canonical rank prefix of the genuine horizon-0 actualWord suffices.
def canonicalLead (E D:Nat):Lead:=
  match parseMarked .decision E.bits with
  | none=>⟨E,lengthCarrier D.size,0,0,0⟩
  | some C=>⟨E,lengthCarrier D.size,lengthCarrier C.q,lengthCarrier (width C.q),
    decodeBits (actualWord .decision C [] 0)⟩

theorem canonicalLead_E (E D:Nat):(canonicalLead E D).E=E:=by
  unfold canonicalLead;split <;> rfl
theorem canonicalLead_D (E D:Nat):(canonicalLead E D).D.size=D.size:=by
  unfold canonicalLead;split <;> exact lengthCarrier_size _
theorem canonicalLead_valid (l:Lead)(h:legalLead l):legalLead (canonicalLead l.E l.D):=by
  obtain ⟨C,hp⟩:=std_code_legal (legalLead_valid l h)
  change parseMarked .decision l.E.bits=some C at hp
  unfold canonicalLead
  rw [hp,legalLead]
  simp only [lengthCarrier_size]
  refine ⟨h.1,?_⟩
  let W:=actualWord .decision C [] 0
  have hc:Canon W:=by unfold W actualWord packTrace;exact marked_canon _
  have hb:(decodeBits W).bits=W:=decode_canon_bits _ hc
  have ht:=(valid_native_formula_exact (F:=[]) hp).mpr (actualWord_checks (F:=[]) 0 hp)
  have hs:=ht.1
  rw [static_rebase] at hs
  change Eval stdCanonical (fun i=>if i=0 then C.q else width C.q)
    (fun i=>if i=0 then stdStr l.E else stdStr (decodeBits W)) (staticFormula .decision)
  apply (std_evalI _ _ _).mpr
  have he:(fun i=>(if i=0 then stdStr l.E else stdStr (decodeBits W)).val)=(fun i=>if i=0 then l.E.bits else W):=by
    funext i;by_cases hi:i=0 <;> simp [hi,stdStr,hb]
  rwa [he]

theorem canonicalLead_game (l:Lead)(h:legalLead l)(c:Challenge)(r:Reply):
    Game l c r↔Game (canonicalLead l.E l.D) c r:=
  game_legal_replace l _ c r h (canonicalLead_valid l h) (canonicalLead_E _ _).symm (canonicalLead_D _ _).symm

def canonicalReply (r:Reply):Reply:=
    ⟨lengthCarrier r.T.size,lengthCarrier r.Q.size,lengthCarrier r.B.size,lengthCarrier r.N.size,r.Z,r.K,r.a⟩

theorem canonicalReply_game (l:Lead)(c:Challenge)(r:Reply):Game l c r↔Game l c (canonicalReply r):=
  game_carrier_congr l l c r _ rfl rfl rfl rfl rfl
    (lengthCarrier_size _).symm (lengthCarrier_size _).symm (lengthCarrier_size _).symm (lengthCarrier_size _).symm rfl rfl rfl

#print axioms game_components
#print axioms game_legal_replace
#print axioms lengthCarrier_size
#print axioms canonicalLead_valid
#print axioms canonicalLead_game
#print axioms canonicalReply_game
end
end G3510
