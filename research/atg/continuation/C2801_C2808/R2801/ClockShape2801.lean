import PaperIIPCMSizeSynthesis
namespace R2801
open PaperI.Native ATG.PaperII PCMNativeCert PCMCheckerWord

def elapsed (L : Nat) := 2*L+(2*L+1)*2^L

def counter (L n : Nat) := n%(2^L)

theorem no_early_overflow (L n : Nat) (hn : n<2^L) :
    counter L n=n := Nat.mod_eq_of_lt hn

theorem wrap_exact (L : Nat) : counter L (2^L)=0 := Nat.mod_self _

theorem schedule_elapsed (L : Nat) :
    (List.replicate (2^L) (2*L+1)).sum + 2*L=elapsed L := by
  have h (n a : Nat) : (List.replicate n a).sum=n*a := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
  rw [h]
  simp [elapsed,Nat.mul_comm,Nat.add_comm]

def canonical (C : Code) (raw : Word) (Z : List Config) (t d : Nat) : Cert :=
  ⟨List.replicate t true,List.replicate d true,
    packTrace .decision C.q raw.length t (rankRows C.q)
      (Z.map (encodeWire .decision C.q raw.length t)),
    ClockRecord.rectangle (raw.length+2) t d⟩

/-- The exact literal record size is a function of q,n,t,d alone,
not the computed values or the YES/NO terminal sign. -/
theorem canonical_size_exact {E raw : Word} {C : Code}
    {Z : List Config} {t d : Nat}
    (he : parseMarked .decision E=some C)
    (hz : RowsSem .decision (some C) raw t Z) :
    (encodeCert (canonical C raw Z t d)).length =
      2*(t+d+((C.q+2)*width C.q+
        (t+1)*(C.q+2+(raw.length+2)+15*(t+1))+1)+
        (2*((d+1)*(t+1))+2*(d+1)+1))+9 := by
  have hcheck := (checkRows_exact _ _ _ _ _).mpr hz
  have hpack := checked_packed_roundtrip_valid he hcheck
  obtain ⟨R,Z',hg,heq,_⟩ := (checkPacked_exact (unmark_mark raw)).mp hpack
  have htrace := packTrace_length hg
  rw [traceMachine_valid he] at htrace heq
  simp [codeQ,tapes,outWidth] at htrace
  simp only [codeQ] at heq
  rw [←heq] at htrace
  rw [ATG.PaperII.PCMSizeSynthesis.encodeCert_length]
  simp only [canonical,List.length_replicate,
    ATG.PaperII.PCMSizeSynthesis.rect_encoded_length,htrace]
#print axioms no_early_overflow
#print axioms wrap_exact
#print axioms schedule_elapsed
#print axioms canonical_size_exact
end R2801
