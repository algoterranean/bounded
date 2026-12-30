import PaperINativeSATStandardBridge
import PaperIIPCMNativeCert
namespace ATG.PaperII.ActualFiniteSAT2925
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATStandardBridge PaperI.NativeSATClauseRun
open PCMNativeCert
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

-- Actual reserved exhaustive machine over genuine encoded CNFs.
-- Finite list can be the parser enumeration of every legal marked word
-- of physical length at most N; no uniform FP degree is claimed.
def correctRow2925(f:CNF)(v:Bool)(t:Nat)(cs:List Config):Prop:=
  firstTerminalRows .decision nativeCode (formulaBits f) t cs∧
    (cs.getD t (initial .decision (some nativeCode) t)).state=
      (if v then nativeCode.q else nativeCode.q+1)∧
    (v=true↔∃a:Bits,RawParser.verify (encodeCNF f) (mark a)=true)

theorem realRowExists2925(f:CNF):∃v t cs,correctRow2925 f v t cs:=by
  classical
  let v:=decide (∃a:Bits,RawParser.verify (encodeCNF f) (mark a)=true)
  have hv:v=true↔∃a:Bits,RawParser.verify (encodeCNF f) (mark a)=true:=by simp [v]
  obtain ⟨t,cs,hf,hs⟩:=native_actual_parser_terminal f v hv
  exact ⟨v,t,cs,hf,hs,hv⟩

theorem finiteRowBound2925(fs:List CNF):
    ∃D:Nat,0<D∧∀f∈fs,∃v t cs,t≤D∧correctRow2925 f v t cs:=by
  induction fs with
  | nil=>exact ⟨1,by decide,by simp⟩
  | cons f fs ih=>
    obtain ⟨D,hD,hfs⟩:=ih
    obtain ⟨v,t,cs,hrow⟩:=realRowExists2925 f
    refine ⟨D+t,by omega,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact ⟨v,t,cs,by omega,hrow⟩
    · obtain ⟨u,s,ds,hs,hr⟩:=hfs g hg
      exact ⟨u,s,ds,by omega,hr⟩

theorem windowCertificate2925(fs:List CNF):
    ∃D:Nat,0<D∧∀f∈fs,∀w:Bits,∃c:Cert,deg c=D∧
      ((decision nativeWord (encodeCNF f) c=some true∧
          ∃a:Bits,RawParser.verify (encodeCNF f) (mark a)=true)∨
       (decision nativeWord (encodeCNF f) c=some false∧
          RawParser.verify (encodeCNF f) (mark w)=false)):=by
  obtain ⟨D,hD,hfs⟩:=finiteRowBound2925 fs
  refine ⟨D,hD,?_⟩
  intro f hf w
  obtain ⟨v,t,cs,ht,hrows,hfinal,hv⟩:=hfs f hf
  have hclock:t≤((formulaBits f).length+2)^D:=by
    exact Nat.le_trans ht (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by omega) _))
  obtain ⟨c,_,hd,hc⟩:=make_terminal_cert native_parses hrows hD hclock
  have he:decision nativeWord (encodeCNF f) c=some v:=by
    change decision nativeWord (mark (formulaBits f)) c=some v
    unfold decision
    rw [hc]
    simp only [Bind.bind,Option.bind,hfinal]
    cases v <;> simp
  refine ⟨c,hd,?_⟩
  cases v
  · right
    refine ⟨he,?_⟩
    by_cases h:RawParser.verify (encodeCNF f) (mark w)=true
    · exact False.elim (Bool.false_ne_true (hv.mpr ⟨w,h⟩))
    · simpa using h
  · exact Or.inl ⟨he,hv.mp rfl⟩

#print axioms realRowExists2925
#print axioms finiteRowBound2925
#print axioms windowCertificate2925
end ATG.PaperII.ActualFiniteSAT2925
