import ReentryFull3610
namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.PAResearch.L3346 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
open Arithmetic (feval teval)
-- Free [q,b,n,T,row,W,x,width,head,ip].
def clearPrefixEnv3610(A:Arithmetic.{0})(q b n T row W x width head ip:A.α):A.Env:=
 fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then row else
  if j=5 then W else if j=6 then x else if j=7 then width else if j=8 then head else ip

def clearPrefixD3610:DFormula:=dand
 (bitD (.var 5) (stateT3346 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (nTerm3101 7)))
 (dand (bitD (.var 5) (inputT3386 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 9)))
  (dand (bitD (.var 5) (candHeadT3402 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 8)))
   (dand (twoBitsD3346 (.var 5) (candCellT3402 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero))
    (dand (.all (.imp (dlt (.var 0) (.var 9))
     (dand (.imp (bitD (.var 7) (.var 0)) (oneBitsD3346 (.var 6) (candCellT3402 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.succ (.var 0)))))
      (.imp (.neg (bitD (.var 7) (.var 0))) (zeroBitsD3586 (.var 6) (candCellT3402 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.succ (.var 0))))))))
     (.all (.imp (dlt (.var 9) (.var 0)) (.imp (dle (.var 0) (.var 4))
       (zeroBitsD3586 (.var 6) (candCellT3402 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 0))))))))))

theorem clearPrefixExact3610(q b n T row W x width head ip:A.α):
 feval E (clearPrefixEnv3610 A q b n T row W x width head ip) clearPrefixD3610↔
 ClearCandidatePrefix3610 A P q b n T row W x width head ip:=by
 unfold clearPrefixD3610 ClearCandidatePrefix3610
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,stateTExact3346 A P,bitD_internal E H Q,inputTExact3386 A P,
  bitD_internal E H Q,candHeadTExact3402 A P,twoPairExact3586 A P,candCellTExact3402 A P]
 simp only [Arithmetic.teval,clearPrefixEnv3610,nTermEval3101 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr
 · apply forall_congr';intro p
   change (feval E _ (dlt _ _)→feval E _ (dand _ _))↔_
   rw [Arithmetic.dlt_eval E H,Arithmetic.dand_eval]
   apply imp_congr Iff.rfl
   apply and_congr
   · change (feval E _ (bitD _ _)→feval E _ (oneBitsD3346 _ _))↔_
     rw [bitD_internal E H Q,onePairExact3586 A P,candCellTExact3402 A P,scEq3005 A P];rfl
   · change (¬feval E _ (bitD _ _)→feval E _ (zeroBitsD3586 _ _))↔_
     rw [bitD_internal E H Q,zeroBitsExact3586 A P,candCellTExact3402 A P,scEq3005 A P];rfl
 · apply forall_congr';intro p
   change (feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ (zeroBitsD3586 _ _))↔_
   rw [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,zeroBitsExact3586 A P,candCellTExact3402 A P];rfl

-- Free [width,q,b,n,T,start,W,x,ip], prepend k then existential head.
def clearScanEnv3610(A:Arithmetic.{0})(width q b n T start W x ip:A.α):A.Env:=
 fun j=>if j=0 then width else if j=1 then q else if j=2 then b else if j=3 then n else if j=4 then T else
 if j=5 then start else if j=6 then W else if j=7 then x else ip
def clearScanMap3610:TS:=fun j=>
 if j=0 then .var 3 else if j=1 then .var 4 else if j=2 then .var 5 else if j=3 then .var 6 else
 if j=4 then .add (.var 7) (.var 1) else if j=5 then .var 8 else if j=6 then .var 9 else if j=7 then .var 2 else if j=8 then .var 0 else .var 10
def clearScanD3610:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF clearScanMap3610 clearPrefixD3610)))

theorem clearScanExact3610(k width q b n T start W x ip:A.α):
 feval E (Arithmetic.push k (clearScanEnv3610 A width q b n T start W x ip)) clearScanD3610↔
 (leP A k width→∃h,A.add k h=width∧ClearCandidatePrefix3610 A P q b n T (A.add start k) W x width h ip):=by
 unfold clearScanD3610
 change (feval E _ (dle _ _)→∃h,feval E (Arithmetic.push h _) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 apply exists_congr;intro h
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval]
 have he:Arithmetic.envT E (Arithmetic.push h (Arithmetic.push k (clearScanEnv3610 A width q b n T start W x ip))) clearScanMap3610=
   clearPrefixEnv3610 A q b n T (A.add start k) W x width h ip:=by
   funext j
   unfold Arithmetic.envT clearScanMap3610
   by_cases hj:j<9
   · have hJ:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8:=by omega
     rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
   · have h0:j≠0:=by omega
     have h1:j≠1:=by omega
     have h2:j≠2:=by omega
     have h3:j≠3:=by omega
     have h4:j≠4:=by omega
     have h5:j≠5:=by omega
     have h6:j≠6:=by omega
     have h7:j≠7:=by omega
     have h8:j≠8:=by omega
     simp only [clearPrefixEnv3610,h0,h1,h2,h3,h4,h5,h6,h7,h8,if_false]
     rfl
 rw [he,clearPrefixExact3610 A P]
 rfl

include P in
theorem clearCandidateAll3610(raw:List Bool)(q b:Nat)(hq:9<q)
 (n T start W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width T)
 (hBase:ClearCandidatePrefix3610 A P (N q) (N b) n T start W x width width ip)
 (hTable:∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b 7 a tr 7 0 0 1)
 (hExit:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 7 a 2 9 0 1 1):
 let r:=sc M (A.add start width)
 (M).bit (stateAtI M (N q) (N b) n T r (N 9)) W∧
 (M).bit (inputAtI M (N q) (N b) n T r ip) W∧
 (M).bit (headAtI M (N q) (N b) n T r (N 2) A.zero) W∧
 ∀p,leP A p T→pairAtI M W (cellAtI M (N q) (N b) n T r (N 2) p) (N 0):=by
 let ρ:=clearScanEnv3610 A width (N q) (N b) n T start W x ip
 have hb:feval E (Arithmetic.push A.zero ρ) clearScanD3610:=(clearScanExact3610 A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>by
   refine ⟨width,zero_add A C _,?_⟩;rwa [(C).add0])
 have hs:∀k,feval E (Arithmetic.push k ρ) clearScanD3610→feval E (Arithmetic.push (A.succ k) ρ) clearScanD3610:=by
   intro k hk
   apply (clearScanExact3610 A P _ _ _ _ _ _ _ _ _ _).mpr
   intro hK
   have hlt:ltP A k width:=(succ_le_lt A C _ _).mp hK
   obtain ⟨h,he,hF⟩:=(clearScanExact3610 A P _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt)
   rcases zero_or_succ A C h with hz|⟨p,hp⟩
   · rw [hz,(C).add0] at he;exact False.elim (lt_irrefl A C _ (he ▸ hlt))
   subst h
   have hH:leP A (sc M p) T:=by
      rw [scEq3005 A P];rw [←he] at hSize
      exact le_trans A C _ _ _ (add_ge_right A C _ _) hSize
   have hi:ltP A (A.add start k) T:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hNext:=clearCandidateAdvance3610 A P raw q b hq n T (A.add start k) W F x width p ip hTrace hi hip hH
      (by rw [scEq3005 A P];exact hF) hTable
   refine ⟨p,by rwa [succ_add A C,←(C).addS],?_⟩
   rw [(C).addS,←scEq3005 A P]
   exact hNext
 obtain ⟨h,he,hF⟩:=(clearScanExact3610 A P _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C clearScanD3610 ρ hb hs width) (le_refl A C _)
 have hz:h=A.zero:=add_cancel_left A C _ _ _ (he.trans ((C).add0 _).symm)
 subst h
 exact clearCandidateExit3610 A P raw q b hq n T (A.add start width) W F x width ip hTrace hEnd hip hF hExit
#print axioms clearPrefixExact3610
#print axioms clearScanExact3610
#print axioms clearCandidateAll3610
include P in
theorem clearSpentCandidate3618(raw:List Bool)(q b:Nat)(hq:9<q)
 (n T row W F x width ip fh:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add (sc M row) width) T)
 (hip:leP A ip (sc M n))(hWidth:leP A (sc M width) T)(hf:leP A fh T)
 (hState:(M).bit (stateAtI M (N q) (N b) n T row (N 5)) W)
 (hInput:(M).bit (inputAtI M (N q) (N b) n T row ip) W)
 (hHead:(M).bit (headAtI M (N q) (N b) n T row (N 2) (sc M width)) W)
 (hTape:WitnessTape3434 A P (N q) (N b) n T row W x width)
 (hBlank:BlankTail3514 A P (N q) (N b) n T row W width)
 (hFlag:FlagZero3530 A P (N q) (N b) n T row W fh)
 (hEntry:∀a:Nat,a≤3→StdFlagCandidateRow3610 raw q b 5 a 2 0 7 0 0 1)
 (hTable:∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b 7 a tr 7 0 0 1)
 (hExit:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 7 a 2 9 0 1 1):
 let r:=sc M (A.add (sc M row) width)
 (M).bit (stateAtI M (N q) (N b) n T r (N 9)) W∧
 (M).bit (inputAtI M (N q) (N b) n T r ip) W∧
 (M).bit (headAtI M (N q) (N b) n T r (N 2) A.zero) W∧
 ∀p,leP A p T→pairAtI M W (cellAtI M (N q) (N b) n T r (N 2) p) (N 0):=by
 have hR:ltP A row T:=lt_le_trans A C _ _ _ (lt_self_succ A C row) (by
   rw [←scEq3005 A P]
   exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hEnd))
 have hW:leP A width T:=by
   apply le_trans A C _ _ _ _ hWidth
   rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
 have hBase:=clearCandidateEntry3610 A P raw q b (by omega) n T row W F x width ip fh hTrace hR hip hWidth hf hState hInput hHead hTape hBlank hFlag hEntry
 exact clearCandidateAll3610 A P raw q b hq n T (sc M row) W F x width ip hTrace hEnd hip hW hBase hTable hExit
#print axioms clearSpentCandidate3618
include P in
theorem clearCandidateAt3618(raw:List Bool)(q b:Nat)(hq:9<q)
 (n T start W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width T)
 (hBase:ClearCandidatePrefix3610 A P (N q) (N b) n T start W x width width ip)
 (hTable:∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b 7 a tr 7 0 0 1)
 (k:A.α)(hk:leP A k width):
 ∃h,A.add k h=width∧ClearCandidatePrefix3610 A P (N q) (N b) n T (A.add start k) W x width h ip:=by
 let ρ:=clearScanEnv3610 A width (N q) (N b) n T start W x ip
 have hb:feval E (Arithmetic.push A.zero ρ) clearScanD3610:=(clearScanExact3610 A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>by
   refine ⟨width,zero_add A C _,?_⟩;rwa [(C).add0])
 have hs:∀k,feval E (Arithmetic.push k ρ) clearScanD3610→feval E (Arithmetic.push (A.succ k) ρ) clearScanD3610:=by
   intro k hk
   apply (clearScanExact3610 A P _ _ _ _ _ _ _ _ _ _).mpr
   intro hK
   have hlt:ltP A k width:=(succ_le_lt A C _ _).mp hK
   obtain ⟨h,he,hF⟩:=(clearScanExact3610 A P _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt)
   rcases zero_or_succ A C h with hz|⟨p,hp⟩
   · rw [hz,(C).add0] at he;exact False.elim (lt_irrefl A C _ (he ▸ hlt))
   subst h
   have hH:leP A (sc M p) T:=by
      rw [scEq3005 A P];rw [←he] at hSize
      exact le_trans A C _ _ _ (add_ge_right A C _ _) hSize
   have hi:ltP A (A.add start k) T:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hNext:=clearCandidateAdvance3610 A P raw q b hq n T (A.add start k) W F x width p ip hTrace hi hip hH
      (by rw [scEq3005 A P];exact hF) hTable
   refine ⟨p,by rwa [succ_add A C,←(C).addS],?_⟩
   rw [(C).addS,←scEq3005 A P]
   exact hNext
 exact (clearScanExact3610 A P _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C clearScanD3610 ρ hb hs k) hk
#print axioms clearCandidateAt3618
include P in
theorem clearCandidateCoverage3618(raw:List Bool)(q b:Nat)(hq:9<q)
 (n T start W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width T)
 (hBase:ClearCandidatePrefix3610 A P (N q) (N b) n T start W x width width ip)
 (hTable:∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b 7 a tr 7 0 0 1):
 ∀t,leP A start t→ltP A t (sc M (A.add start width))→
 StateIn3514 A P (N q) (N b) n T t W [7]:=by
 intro t hs hf
 obtain ⟨k,hk⟩:=hs
 have hK:leP A k width:=by
   rw [scEq3005 A P] at hf
   have h:= (lt_succ_le A C _ _).mp hf
   rw [←hk] at h
   exact add_le_cancel_left A C _ _ _ h
 obtain ⟨r,hr,hF⟩:=clearCandidateAt3618 A P raw q b hq n T start W F x width ip hTrace hEnd hip hSize hBase hTable k hK
 exact ⟨7,by simp,hk ▸ hF.1⟩
#print axioms clearCandidateCoverage3618
include P in
theorem clearCandidateQuiet3618(raw:List Bool)(q b j:Nat)(hq:9<q)(hj:j<5)
 (n T start W F x width ip h:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width T)
 (hBase:ClearCandidatePrefix3610 A P (N q) (N b) n T start W x width width ip)
 (hTable:∀a tr:Nat,a≤3→tr≤1→StdVerifyRow3410 raw q b 7 a tr 7 0 0 1)
 (ho:leP A h T)(hHead:(M).bit (headAtI M (N q) (N b) n T start (N j) h) W)
 (hQuiet:StdQuietTape3538 raw q b 7 j true):
 QuietFrame3538 A P (N q) (N b) n T start (sc M (A.add start width)) W h j true:=by
 have hB:leP A (sc M (A.add start width)) T:=by
   rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hEnd
 have hL:leP A start (sc M (A.add start width)):=le_trans A C _ _ _ (add_ge_left A _ _) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 exact quietByCoverage3578 A P raw q b j hj [7] n T start _ W F h hTrace hB hL ho
   (clearCandidateCoverage3618 A P raw q b hq n T start W F x width ip hTrace hEnd hip hSize hBase hTable)
   (fun s hs=>by simp at hs;subst s;omega)
   (fun s hs=>by simp at hs;subst s;exact hQuiet) hHead
#print axioms clearCandidateQuiet3618
end ATG.PAResearch.L3554
