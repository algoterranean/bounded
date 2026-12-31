import BackWiped3626
namespace ATG.PAResearch.L3626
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

open ATG.PAResearch.L3618 ATG.PAResearch.L3554


include P in
theorem wipeBackAll3626(raw:List Bool)(q b:Nat)(hq:15<q)
 (n T start W F x ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add (sc M (A.add start n)) n) T)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)
 (hBase:WipeMeasure3626 A P (N q) (N b) n T start W A.zero ip)
 (hWipe:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 1 11 0 2 1)
 (hRight:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 2 13 0 0 1)
 (hBack:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 13 a 0 13 0 0 1)
 (hLeft:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 13 a 2 15 2 1 1):
 let row:=sc M (A.add (sc M (A.add start n)) n)
 (M).bit (stateAtI M (N q) (N b) n T row (N 15)) W∧
 (M).bit (inputAtI M (N q) (N b) n T row ip) W∧
 (M).bit (headAtI M (N q) (N b) n T row (N 3) A.zero) W∧
 pairAtI M W (cellAtI M (N q) (N b) n T row (N 3) A.zero) (N 2)∧
 ∀p,ltP A p (sc M n)→pairAtI M W (cellAtI M (N q) (N b) n T row (N 3) (sc M p)) (N 0):=by
 have hT:ltP A (A.add start n) T:=lt_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _)
    (le_lt_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 have hB:=wipeMeasureAll3626 A P raw q b (by omega) n T start W F x ip hTrace hT hip hn hBase hWipe hRight
 exact backWipedAll3626 A P raw q b hq n T (sc M (A.add start n)) W F x n ip hTrace hEnd hip (le_refl A C _) hn hB hBack hLeft
#print axioms wipeBackAll3626

include P in
theorem wipeBackCoverage3626(raw:List Bool)(q b:Nat)(hq:15<q)
 (n T start W F x ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add (sc M (A.add start n)) n) T)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)
 (hBase:WipeMeasure3626 A P (N q) (N b) n T start W A.zero ip)
 (hWipe:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 1 11 0 2 1)
 (hRight:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 2 13 0 0 1)
 (hBack:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 13 a 0 13 0 0 1):
 ∀t,leP A start t→ltP A t (sc M (A.add (sc M (A.add start n)) n))→
 StateIn3514 A P (N q) (N b) n T t W [11,13]:=by
 intro t ht hEndT
 have hT:ltP A (A.add start n) T:=lt_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _)
   (le_lt_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 let mid:=sc M (A.add start n)
 by_cases hlt:ltP A t mid
 · obtain ⟨k,hk⟩:=ht
   have hK:leP A k n:=by
     rw [show mid=sc M (A.add start n) from rfl,scEq3005 A P] at hlt
     have h:leP A t (A.add start n):=(lt_succ_le A C _ _).mp hlt
     rw [←hk] at h
     exact add_le_cancel_left A C _ _ _ h
   have hF:=wipeMeasureAt3626 A P raw q b (by omega) n T start W F x ip hTrace hT hip hn hBase hWipe k hK
   exact ⟨11,by simp,hk ▸ hF.1⟩
 · have hle:leP A mid t:=not_lt_le A C _ _ hlt
   obtain ⟨k,hk⟩:=hle
   have hK:leP A k n:=by
     rw [scEq3005 A P] at hEndT
     have h:leP A t (A.add mid n):=(lt_succ_le A C _ _).mp hEndT
     rw [←hk] at h
     exact add_le_cancel_left A C _ _ _ h
   have hB:=wipeMeasureAll3626 A P raw q b (by omega) n T start W F x ip hTrace hT hip hn hBase hWipe hRight
   obtain ⟨r,hr,hF⟩:=backWipedAt3626 A P raw q b hq n T mid W F x n ip hTrace hEnd hip (le_refl A C _) hn hB hBack k hK
   exact ⟨13,by simp,hk ▸ hF.1⟩

include P in
theorem wipeBackQuiet3626(raw:List Bool)(q b j:Nat)(hq:15<q)(hj:j<5)
 (n T start W F x ip h:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add (sc M (A.add start n)) n) T)(hip:leP A ip (sc M n))(hn:leP A (sc M n) T)
 (hBase:WipeMeasure3626 A P (N q) (N b) n T start W A.zero ip)
 (hWipe:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 1 11 0 2 1)
 (hRight:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 11 a 2 13 0 0 1)
 (hBack:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 13 a 0 13 0 0 1)
 (ho:leP A h T)(hHead:(M).bit (headAtI M (N q) (N b) n T start (N j) h) W)
 (hQuiet:∀s∈([11,13]:List Nat),StdQuietTape3538 raw q b s j true):
 QuietFrame3538 A P (N q) (N b) n T start (sc M (A.add (sc M (A.add start n)) n)) W h j true:=by
 have hB:leP A (sc M (A.add (sc M (A.add start n)) n)) T:=by
   rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hEnd
 have hL:leP A start (sc M (A.add (sc M (A.add start n)) n)):=by
   simp only [scEq3005 A P]
   exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _))
     (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))))
 exact quietByCoverage3578 A P raw q b j hj [11,13] n T start _ W F h hTrace hB hL ho
   (wipeBackCoverage3626 A P raw q b hq n T start W F x ip hTrace hEnd hip hn hBase hWipe hRight hBack)
   (fun s hs=>by simp at hs;rcases hs with h|h <;> omega) hQuiet hHead
#print axioms wipeBackCoverage3626
#print axioms wipeBackQuiet3626
end ATG.PAResearch.L3626
