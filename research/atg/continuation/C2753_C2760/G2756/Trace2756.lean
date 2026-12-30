import Std
namespace ATG.G2756.Trace

-- RWZ trace density lower target exponent: prior seed subset density
-- ≥2^{-a*m}, then each extra response costs output width plus six slack bits.
def cost (a m j:Nat):Nat:=a*m+j*(m+6)

theorem cost_step (a m j:Nat):cost a m (j+1)=cost a m j+m+6:=by unfold cost;rw [Nat.succ_mul];omega

theorem enough_error_slack (a m q j:Nat)(hj:j<q):
    cost a m j+m+6≤cost a m q:=by
  rw [←cost_step]
  unfold cost
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

-- A fixed trace matches one target per seed (the actual source output),
-- not one per possible teacher code or proof branch. Its uniform ideal
-- seed-output event has cardinality exactly number of matching seeds.
def traceGraph {S T:Type} (ok:S→Bool)(query:S→T)(seeds:List S):List (S×T):=
  (seeds.filter ok).map (fun r=>(r,query r))

theorem graph_card {S T:Type}(ok:S→Bool)(query:S→T)(seeds:List S):
    (traceGraph ok query seeds).length=(seeds.filter ok).length:=by simp [traceGraph]

-- A narrower common seed class supports a winning transfer only if all
-- genuine replies compile to exact preimages; then fixed-generator win
-- would transfer on that same class. No assumption all extractor seeds fit.
variable {Seed Reply Raw Target:Type}
def Wins {A:Type}(g:A→Target)(cs:List A):List (List A→Target)→Prop
  | []=>False
  | f::fs=>∀ c,g c=f cs→Wins g (cs++[c]) fs

def translate (comp:Reply→Raw)(fs:List (List Raw→Target)):List (List Reply→Target):=
  fs.map (fun f cs=>f (cs.map comp))
theorem transfer (C:Reply→Target)(G:Raw→Target)(comp:Reply→Raw)(cs:List Reply)
    (fs:List (List Raw→Target))(h:∀ s,G (comp s)=C s)
    (win:Wins G (cs.map comp) fs):Wins C cs (translate comp fs):=by
  induction fs generalizing cs with
  | nil=>exact win
  | cons f fs ih=>
    intro s hs
    have hh:G (comp s)=f (cs.map comp):=by rw [h];exact hs
    have ww:=win (comp s) hh
    apply ih (cs++[s])
    simpa [List.map_append] using ww

#print axioms cost_step
#print axioms enough_error_slack
#print axioms graph_card
#print axioms transfer
end ATG.G2756.Trace
