import FlipEcho3473
namespace ATG.PAResearch.A3473
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.A3369 ATG.PAResearch.A3425 ATG.PAResearch.A3433 ATG.PAResearch.A3457
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def s3 (i:A.α):A.α:=A.succ (A.succ (A.succ i))

include P in
theorem triplePay3473(i T:A.α)(h:leP A (s3 A i) T):
 ltP A i T∧ltP A (A.succ i) T∧ltP A (A.succ (A.succ i)) T:=by
 have h2:ltP A (A.succ (A.succ i)) T:=(succ_le_lt A C _ _).mp h
 have h1:=lt_trans A C _ _ _ (lt_self_succ A C _) h2
 exact ⟨lt_trans A C _ _ _ (lt_self_succ A C _) h1,h1,h2⟩

-- Three exact finite reverse-read rows, on arbitrary internal offset p.
include P in
theorem reverse3_3473(ρ:A.Env)(q b n T i e W F mx K U r a B out p:A.α)
 (s0 s1 s2 s3' d2 d1 d0:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (s3 A i) T)(ho:leP A out T)
 (hs0:s0<67)(hs1:s1<67)(hs2:s2<67)(hs3:s3'<68)
 (hv2:d2<3)(hv1:d1<3)(hv0:d0<3)
 (t0:StillTable s0 0 d2 s1 0 d2 1 0)(t1:StillTable s1 0 d1 s2 0 d1 1 0)(t2:StillTable s2 0 d0 s3' 0 d0 1 0)
 (r2:ClearV A P mx K U r a B (num M 1) (s3 A p)=num M d2)
 (r1:ClearV A P mx K U r a B (num M 1) (A.succ (A.succ p))=num M d1)
 (r0:ClearV A P mx K U r a B (num M 1) (A.succ p)=num M d0)
 (hf:ClearFrame A P q b n T i (num M s0) (A.succ n) (s3 A p) mx K U r a B out W):
 ClearFrame A P q b n T (s3 A i) (num M s3') (A.succ n) p mx K U r a B out W:=by
 obtain ⟨h0,h1,h2⟩:=triplePay3473 A P i T hEnd
 have f1:=clearLeft3473 A P ρ q b n T i e W F mx K U r a B out (A.succ (A.succ p)) s0 d2 s1 ctx h0 ho hs0 hv2 (by omega) t0 r2 hf
 have f2:=clearLeft3473 A P ρ q b n T (A.succ i) e W F mx K U r a B out (A.succ p) s1 d1 s2 ctx h1 ho hs1 hv1 (by omega) t1 r1 f1
 exact clearLeft3473 A P ρ q b n T (A.succ (A.succ i)) e W F mx K U r a B out p s2 d0 s3' ctx h2 ho hs2 hv0 hs3 t2 r0 f2

include P in
theorem revClose3473(ρ:A.Env)(q b n T i e W F mx K U r a B out p:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (s3 A i) T)(ho:leP A out T)
 (r2:ClearV A P mx K U r a B (num M 1) (s3 A p)=num M 1)
 (r1:ClearV A P mx K U r a B (num M 1) (A.succ (A.succ p))=A.zero)
 (r0:ClearV A P mx K U r a B (num M 1) (A.succ p)=A.zero)
 (hf:ClearFrame A P q b n T i (num M 43) (A.succ n) (s3 A p) mx K U r a B out W):
 ClearFrame A P q b n T (s3 A i) (num M 50) (A.succ n) p mx K U r a B out W:=
 reverse3_3473 A P ρ q b n T i e W F mx K U r a B out p 43 45 47 50 1 0 0 ctx hEnd ho
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by unfold StillTable;decide) (by unfold StillTable;decide) (by unfold StillTable;decide) r2 r1 r0 hf

include P in
theorem revTerm3473(ρ:A.Env)(q b n T i e W F mx K U r a B out p:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (s3 A i) T)(ho:leP A out T)
 (r2:ClearV A P mx K U r a B (num M 1) (s3 A p)=num M 1)
 (r1:ClearV A P mx K U r a B (num M 1) (A.succ (A.succ p))=A.zero)
 (r0:ClearV A P mx K U r a B (num M 1) (A.succ p)=num M 1)
 (hf:ClearFrame A P q b n T i (num M 50) (A.succ n) (s3 A p) mx K U r a B out W):
 ClearFrame A P q b n T (s3 A i) (num M 57) (A.succ n) p mx K U r a B out W:=
 reverse3_3473 A P ρ q b n T i e W F mx K U r a B out p 50 52 54 57 1 0 1 ctx hEnd ho
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by unfold StillTable;decide) (by unfold StillTable;decide) (by unfold StillTable;decide) r2 r1 r0 hf

include P in
theorem revStroke3473(ρ:A.Env)(q b n T i e W F mx K U r a B out p:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (s3 A i) T)(ho:leP A out T)
 (r2:ClearV A P mx K U r a B (num M 1) (s3 A p)=A.zero)
 (r1:ClearV A P mx K U r a B (num M 1) (A.succ (A.succ p))=A.zero)
 (r0:ClearV A P mx K U r a B (num M 1) (A.succ p)=num M 1)
 (hf:ClearFrame A P q b n T i (num M 57) (A.succ n) (s3 A p) mx K U r a B out W):
 ClearFrame A P q b n T (s3 A i) (num M 57) (A.succ n) p mx K U r a B out W:=
 reverse3_3473 A P ρ q b n T i e W F mx K U r a B out p 57 58 60 57 0 0 1 ctx hEnd ho
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by unfold StillTable;decide) (by unfold StillTable;decide) (by unfold StillTable;decide) r2 r1 r0 hf

include P in
theorem revSign3473(ρ:A.Env)(q b n T i e W F mx K U r a B out p:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (s3 A i) T)(ho:leP A out T)
 (r2:ClearV A P mx K U r a B (num M 1) (s3 A p)=num M 1)
 (r1:ClearV A P mx K U r a B (num M 1) (A.succ (A.succ p))=num M 1)
 (r0:ClearV A P mx K U r a B (num M 1) (A.succ p)=A.zero)
 (hf:ClearFrame A P q b n T i (num M 57) (A.succ n) (s3 A p) mx K U r a B out W):
 ClearFrame A P q b n T (s3 A i) (num M 66) (A.succ n) p mx K U r a B out W:=
 reverse3_3473 A P ρ q b n T i e W F mx K U r a B out p 57 59 63 66 1 1 0 ctx hEnd ho
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by unfold StillTable;decide) (by unfold StillTable;decide) (by unfold StillTable;decide) r2 r1 r0 hf

include P in
theorem flipSeek3473(ρ:A.Env)(q b n T i e W F mx K U r a B out p:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (s3 A i) T)(ho:leP A out T)
 (r0:ClearV A P mx K U r a B (num M 1) p=A.zero)
 (r1:ClearV A P mx K U r a B (num M 1) (A.succ p)=A.zero)
 (r2:ClearV A P mx K U r a B (num M 1) (A.succ (A.succ p))=num M 1)
 (hf:ClearFrame A P q b n T i (num M 66) (A.succ n) p mx K U r a B out W):
 ClearFrame A P q b n T (s3 A i) (num M 26) (A.succ n) (s3 A p) mx K U r a B out W:=by
 obtain ⟨h0,h1,h2⟩:=triplePay3473 A P i T hEnd
 have f1:=clearRight3473 A P ρ q b n T i e W F mx K U r a B out p 66 0 65 ctx h0 ho (by decide) (by decide) (by decide)
  (by unfold StillTable;decide) r0 hf
 have f2:=clearRight3473 A P ρ q b n T (A.succ i) e W F mx K U r a B out (A.succ p) 65 0 64 ctx h1 ho (by decide) (by decide) (by decide)
  (by unfold StillTable;decide) r1 f1
 exact clearRight3473 A P ρ q b n T (A.succ (A.succ i)) e W F mx K U r a B out (A.succ (A.succ p)) 64 1 26 ctx h2 ho (by decide) (by decide) (by decide)
  (by unfold StillTable;decide) r2 f2

#print axioms triplePay3473
#print axioms reverse3_3473
#print axioms revClose3473
#print axioms revTerm3473
#print axioms revStroke3473
#print axioms revSign3473
#print axioms flipSeek3473
end ATG.PAResearch.A3473
