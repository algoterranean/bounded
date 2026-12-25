import PaperIIConventionalNPBridge
import PaperIIConventionalNative1068
import PaperIICanonicalTimeExact
/-! The exact conventional-to-native endpoint clock construction.
This lemma consumes an actual physical simulator contract for a fixed
machine, not an assumed complexity-class equivalence. Native horizon
padding and first-terminal record conversion use the verified native
execution definitions. -/
set_option maxHeartbeats 1000000
namespace ATG.PaperII.ReverseClock1069
open PaperI.Native Loader CanonicalRecords SourceModel FairProducer
open PNP.Complexity
open StandardNativeDecision ConventionalNative1068 ConventionalNPBridge
open PaperI.ConventionalDecode PaperI.RawSearchDecisionCompiler
noncomputable section

/-- Coefficient sum of the genuine conventional Horner polynomial. -/
def mass : Polynomial→Nat
  | []=>0
  | a::p=>a+mass p

theorem eval_bound (p:Polynomial)(n:Nat):PNP.Complexity.Polynomial.eval p n≤mass p*(n+2)^p.length:=by
  induction p with
  | nil=>exact Nat.zero_le _
  | cons a p ih=>
    change a+n*PNP.Complexity.Polynomial.eval p n≤(a+mass p)*(n+2)^(p.length+1)
    have hpos:0<(n+2)^(p.length+1):=Nat.pow_pos (by omega)
    have ha:a≤a*(n+2)^(p.length+1):=Nat.le_mul_of_pos_right _ hpos
    have hb:n*PNP.Complexity.Polynomial.eval p n≤mass p*(n+2)^(p.length+1):=by
      calc n*PNP.Complexity.Polynomial.eval p n≤(n+2)*(mass p*(n+2)^p.length):=Nat.mul_le_mul (by omega) ih
        _=mass p*(n+2)^(p.length+1):=by rw [Nat.pow_succ];ac_rfl
    rw [Nat.add_mul]
    omega

theorem poly_power (p:Polynomial):∃ d:Nat,0<d∧∀ n:Nat,PNP.Complexity.Polynomial.eval p n≤(n+2)^d:=by
  let d:=mass p+p.length+1
  refine ⟨d,by dsimp [d];omega,?_⟩
  intro n
  have hm:mass p≤(n+2)^(mass p+1):=by
    calc mass p≤2^(mass p+1):=by have h:mass p+1<2^(mass p+1):=Nat.lt_two_pow_self;omega
      _≤(n+2)^(mass p+1):=Nat.pow_le_pow_left (by omega) _
  calc PNP.Complexity.Polynomial.eval p n≤mass p*(n+2)^p.length:=eval_bound p n
    _≤(n+2)^(mass p+1)*(n+2)^p.length:=Nat.mul_le_mul_right _ hm
    _=(n+2)^d:=by rw [←Nat.pow_add];congr 1;dsimp [d];omega

def overhead (p:Polynomial)(a b:Nat):Polynomial:=
  Polynomial.add (Polynomial.scalarMul a (Polynomial.add [1,1] p)) [b]

theorem overhead_exact (p:Polynomial)(a b n:Nat):
    PNP.Complexity.Polynomial.eval (overhead p a b) n=a*(n+PNP.Complexity.Polynomial.eval p n+1)+b:=by
  unfold overhead
  rw [PNP.Complexity.Polynomial.eval_add,PNP.Complexity.Polynomial.eval_scalarMul,PNP.Complexity.Polynomial.eval_add]
  change a*((1+n*(1+n*0))+PNP.Complexity.Polynomial.eval p n)+(b+n*0)=_
  simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

def stopState (A:Code)(h:PNP.TM.HaltState):Nat:=
  match h with | .accept=>A.q | .reject=>A.q+1

/-- At the finite source clock a physical simulator must already be
in the matching literal native terminal at a supplied actual horizon.
The affine bound includes input initialization and all physical
stack moves. No arbitrary accepting record is supplied. -/
def PhysicalClock {n:Nat}(M:PNP.TM.TM n)(A:Code)(a b:Nat):Prop:=
  ∀ (F:PaperI.Native.Bits)(k T:Nat)(h:PNP.TM.HaltState),
    (PNP.TM.steps M (PNP.TM.initConfig M F) k).state=.halted h →
    a*(F.length+k+1)+b≤T →
    (iterate (step .decision (some A) F) (initial .decision (some A) T)
       (a*(F.length+k+1)+b)).state=stopState A h

theorem stop_ge (A:Code)(h:PNP.TM.HaltState):A.q≤stopState A h:=by
  cases h <;> simp [stopState]

theorem actual_lastState (A:Code)(F:PaperI.Native.Bits)(t:Nat):
    lastState A F t=(iterate (step .decision (some A) F) (initial .decision (some A) t) t).state:=by
  unfold lastState records
  rw [makeChain_getD_at _ _ _ _ _ (Nat.le_refl _),←iterate_chain]

/-- A native terminal already reached anywhere before the chosen actual
clock t freezes with exactly the same verdict; first terminal extraction
uses the canonical shorter initialized record. -/
theorem native_first_of_reached (A:Code)(F:PaperI.Native.Bits)(d k:Nat)(hA:Legal .decision A)
    (hk:k≤(F.length+2)^d)(h:PNP.TM.HaltState)
    (hs:(iterate (step .decision (some A) F) (initial .decision (some A) ((F.length+2)^d)) k).state=stopState A h):
    ∃ (t:Nat) (b:Bool),boundedFirst A d F=some t ∧ lastState A F t=(if b then A.q else A.q+1) ∧
      (b=true↔h=.accept):=by
  let T:=(F.length+2)^d
  let f:=step .decision (some A) F
  let c:=initial .decision (some A) T
  have hg:A.q≤(iterate f c k).state:=by change A.q≤(iterate _ _ _).state;rw [hs];exact stop_ge _ _
  have hlast:(iterate f c T).state=stopState A h:=
    (CanonicalTimeNative.terminal_later .decision A F c k T hk hg).trans hs
  have hstop:A.q≤(iterate f c T).state:=by rw [hlast];exact stop_ge _ _
  obtain ⟨t,ht⟩:=firstTerminal_exists f A.q c T hstop
  have hspec:=(firstTerminal_exact f A.q c T t).mp ht
  have htState:(iterate f c t).state=stopState A h:=by
    rw [←CanonicalTimeNative.terminal_later .decision A F c t T hspec.1 hspec.2.1,hlast]
  have hpad:=pad_iterate .decision A F t (T-t) t (serialize_exact _ _ hA) (Nat.le_refl _)
  rw [show t+(T-t)=T by omega] at hpad
  have he:lastState A F t=stopState A h:=by
    rw [actual_lastState]
    exact (congrArg Config.state hpad).symm.trans htState
  cases h
  · exact ⟨t,true,ht,he,by simp⟩
  · exact ⟨t,false,ht,he,by simp⟩

theorem accepted_at_halt {n:Nat}(M:PNP.TM.TM n)(F:PaperI.Native.Bits)(k:Nat)(h:PNP.TM.HaltState)
    (hs:(PNP.TM.steps M (PNP.TM.initConfig M F) k).state=.halted h):
    PNP.TM.accepts M F↔h=.accept:=by
  cases h
  · exact ⟨fun _=>rfl,fun _=>⟨k,hs⟩⟩
  · constructor
    · rintro ⟨j,hj⟩
      exact False.elim (PNP.TM.not_accept_and_reject M F j k hj hs)
    · intro hn;cases hn

/-- Exact endpoint arithmetic and genuine first-terminal reconstruction,
once the checked physical reverse machine is supplied. -/
theorem clocked_of_physical {n:Nat}(M:PNP.TM.TM n)(A:Code)(a b:Nat)
    (hA:Legal .decision A)(sim:PhysicalClock M A a b)
    (hdec:PNP.TM.decides M nativeSATLanguage)(hpoly:polyTime M):
    NativeClockedSAT:=by
  obtain ⟨p,hp⟩:=hpoly
  obtain ⟨d,hd,hbound⟩:=poly_power (overhead p a b)
  refine ⟨A,d,hA,hd,?_⟩
  intro F
  let k:=PNP.Complexity.Polynomial.eval p F.length
  let T:=(F.length+2)^d
  obtain ⟨h,hh⟩:=hp F
  have hB:a*(F.length+k+1)+b≤T:=by
    simpa only [overhead_exact,k,T] using hbound F.length
  obtain ⟨t,v,hst,hstate,hv⟩:=native_first_of_reached A F d _ hA hB h
    (sim F k T h hh hB)
  refine ⟨t,v,hst,hstate,?_⟩
  exact hv.trans ((accepted_at_halt M F k h hh).symm.trans (hdec F).2)

#print axioms eval_bound
#print axioms poly_power
#print axioms overhead_exact
#print axioms actual_lastState
#print axioms native_first_of_reached
#print axioms accepted_at_halt
#print axioms clocked_of_physical
end
end ATG.PaperII.ReverseClock1069
