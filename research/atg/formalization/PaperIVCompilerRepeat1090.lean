import PaperIVCompilerLayer1090

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080 ATG.PaperIVVerifier1088 PNP.TM PNP.Strings

def repeatRaw (n m:U) (base step:RawFamily) : U→FamilyRun
  | []=>⟨base,1⟩
  | _::ts=>let r:=repeatRaw n m base step ts
           let z:=composeRaw n m r.result step
           ⟨z.result,r.ticks+z.ticks+1⟩

def repeatFamily {n m:Nat} (A:Family n m) (B:Family m m):Nat→Family n m
  | 0=>A
  | t+1=>compose (repeatFamily A B t) B

theorem repeatFamily_count {n m:Nat} (A:Family n m) (B:Family m m) (t:Nat) :
    (repeatFamily A B t).gates=A.gates+t*B.gates := by
  induction t with
  | zero=>simp [repeatFamily]
  | succ t ih=>simp [repeatFamily,compose,ih,Nat.add_mul]; omega

theorem repeatRaw_exact {n m:Nat} (A:Family n m) (B:Family m m) (t:Nat) :
    (repeatRaw (u n) (u m) (rawFamily A) (rawFamily B) (u t)).result=
      rawFamily (repeatFamily A B t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    simp only [u,List.replicate_succ,repeatRaw]
    rw [←show u n=List.replicate n () from rfl,←show u m=List.replicate m () from rfl,
        ←show u t=List.replicate t () from rfl]
    rw [ih,composeRaw_exact]
    rfl

theorem addressBudget_dom (n m k L N:Nat) (hn:n≤N) (hm:m≤N) (hk:k≤N) (hL:L≤2*N) :
    addressBudget n m k L≤10*(N+1)^2 := by
  unfold addressBudget
  calc
    _ ≤ N+1+(N+1)*(N+N+1)+N+N+2*N+2 := by gcongr
    _ ≤ _ := by nlinarith

theorem composeRaw_dom {n m p:Nat} (A:Family n m) (B:Family m p) (N:Nat)
    (hn:n≤N) (hm:m≤N) (hp:p≤N) (ha:A.gates≤N) (hb:B.gates≤N) :
    (composeRaw (u n) (u m) (rawFamily A) (rawFamily B)).ticks≤
      60*(N+1)^3 := by
  have hB:=addressBudget_dom n m A.gates (m+B.gates) N hn hm ha (by omega)
  apply (composeRaw_cost A B).trans
  calc
    _ ≤ N*(2*(10*(N+1)^2)+1)+1+
      N*(10*(N+1)^2+1)+1+
      N*(2*(N+N)+3)+1+2*N+2*N+N+4 := by gcongr
    _ ≤ _ := by nlinarith

theorem repeatRaw_cost {n m:Nat} (A:Family n m) (B:Family m m) (T N:Nat)
    (hn:n≤N) (hm:m≤N) (ha:A.gates+T*B.gates≤N) (hb:B.gates≤N) :
    (repeatRaw (u n) (u m) (rawFamily A) (rawFamily B) (u T)).ticks≤
      1+T*(60*(N+1)^3+1) := by
  induction T with
  | zero=>simp [u,repeatRaw]
  | succ t ih=>
    have ht : A.gates+t*B.gates≤N := by
      rw [Nat.add_mul] at ha
      omega
    have hp:=ih ht
    have h1 := composeRaw_dom (repeatFamily A B t) B N hn hm hm (by simpa [repeatFamily_count] using ht) hb
    have hex:=repeatRaw_exact A B t
    change (repeatRaw (u n) (u m) (rawFamily A) (rawFamily B) (()::u t)).ticks≤_
    simp only [repeatRaw,hex,Nat.add_mul,Nat.one_mul]
    omega

theorem repeat_verifier_family {n:Nat} (tm:TM n) (x:BitString) (d T t:Nat) :
    repeatFamily (initFamily tm x d T) (stepFamily tm) t=iterateFamily tm x d T t := by
  induction t with
  | zero=>rfl
  | succ t ih=>simp [repeatFamily,iterateFamily,ih]

def verifierRawRun {n:Nat} (tm:TM n) (x:BitString) (d T:Nat):FamilyRun :=
  let A:=initFamily tm x d T
  let B:=stepFamily (B:=verifierB x d T) tm
  repeatRaw (u d) (u (fields n (verifierB x d T)).length) (rawFamily A) (rawFamily B) (u T)

theorem verifierRaw_exact {n:Nat} (tm:TM n) (x:BitString) (d T:Nat) :
    (verifierRawRun tm x d T).result=rawFamily (iterateFamily tm x d T T) := by
  rw [verifierRawRun,repeatRaw_exact,repeat_verifier_family]

def compilerBound {n:Nat} (tm:TM n) (x:BitString) (d T:Nat):Nat :=
  let F:=(fields n (verifierB x d T)).length
  d+F+8*F+(T+1)*(4*F*(12+40*n))

theorem verifierRaw_cost {n:Nat} (tm:TM n) (x:BitString) (d T:Nat) :
    (verifierRawRun tm x d T).ticks≤1+T*(60*(compilerBound tm x d T+1)^3+1) := by
  unfold verifierRawRun
  apply repeatRaw_cost
  · unfold compilerBound; dsimp; omega
  · unfold compilerBound; dsimp; omega
  · have h:=iterate_family_size tm x d T T
    rw [←repeat_verifier_family tm x d T T,repeatFamily_count] at h
    unfold compilerBound
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  · have h:=step_family_size (B:=verifierB x d T) tm
    unfold compilerBound
    simp only [Nat.add_mul,Nat.one_mul]
    omega

end ATG.PaperIVCompiler1090
