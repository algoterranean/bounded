import ValuationLift
namespace G2444
open G2436 ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open PNP.TM PNP.Strings PNP.Complexity Filter
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem decode_bit (s : List Bool) (i : Nat) :
 (decodeBits s / 2^i)%2=(s[i]?.getD false).toNat := by
 induction i generalizing s with
 | zero =>
   cases s with
   | nil=>rfl
   | cons b r=>
     simp only [pow_zero,Nat.div_one,List.getElem?_cons_zero,Option.getD_some,decodeBits]
     rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by cases b <;>decide)]
 | succ i ih=>
   cases s with
   | nil=>simp [decodeBits]
   | cons b r=>
     rw [pow_succ',←Nat.div_div_eq_div_mul,←decode_drop_one]
     exact ih r

theorem padded_bit (d w j : Nat) :
 (w /2^j)%2=1 ↔ (paddedBits d w)[j]?.getD false=true := by
 have hh:=decode_bit (paddedBits d w) j
 rw [paddedBits_decode] at hh
 rw [hh]
 cases (paddedBits d w)[j]?.getD false <;> decide

def valuationWord {n k} (tm : TM k) (width time : Polynomial)
 (x : Args n) (w : Nat) : List Bool :=
 let d:=width.eval (rawTuple x).length
 let raw:=encodeSD (rawTuple x) (paddedBits d w)
 let T:=time.eval raw.length
 let B:=raw.length+T+1
 let L:=d+1+(T+1)*rowWidth k B
 List.ofFn (fun i : Fin L=>decide (valuationTruth tm raw d T B w i.val))

theorem valuationWord_length {n k} (tm : TM k) (width time : Polynomial)
 (x : Args n) (w : Nat) :
 let d:=width.eval (rawTuple x).length
 let raw:=encodeSD (rawTuple x) (paddedBits d w)
 let T:=time.eval raw.length
 let B:=raw.length+T+1
 (valuationWord tm width time x w).length=d+1+(T+1)*rowWidth k B := by
 dsimp [valuationWord]
 exact List.length_ofFn

theorem valuationWord_bit {n k} (tm : TM k) (width time : Polynomial)
 (x : Args n) (w i : Nat) (hi : i<(valuationWord tm width time x w).length) :
 let d:=width.eval (rawTuple x).length
 let raw:=encodeSD (rawTuple x) (paddedBits d w)
 let T:=time.eval raw.length
 let B:=raw.length+T+1
 (valuationWord tm width time x w)[i]?.getD false=true ↔ valuationTruth tm raw d T B w i := by
 rw [List.getElem?_eq_getElem hi]
 simp only [Option.getD_some]
 unfold valuationWord
 simp only [List.getElem_ofFn,decide_eq_true_eq]

theorem valuationWord_prefix {n k} (tm : TM k) (width time : Polynomial) (x : Args n) (w : Nat)
 (h : w.size≤width.eval (rawTuple x).length) :
 let d:=width.eval (rawTuple x).length
 ((valuationWord tm width time x w).drop 1).take d=paddedBits d w := by
 dsimp only
 let d:=width.eval (rawTuple x).length
 have hL:(valuationWord tm width time x w).length≥d+1:=by
   rw [valuationWord_length];omega
 apply List.ext_getElem
 · rw [List.length_take,List.length_drop,paddedBits_length d w h,Nat.min_eq_left (by omega)]
 · intro i h1 h2
   have hi:i<d:=by rwa [paddedBits_length d w h] at h2
   have he:i+1<(valuationWord tm width time x w).length:=by omega
   have hb:=valuationWord_bit tm width time x w (i+1) he
   have hc:(valuationWord tm width time x w)[i+1]?.getD false=true ↔
       (paddedBits d w)[i]?.getD false=true := by
     let raw:=encodeSD (rawTuple x) (paddedBits d w)
     let T:=time.eval raw.length
     let B:=raw.length+T+1
     change _ ↔ _
     dsimp only at hb
     rw [hb]
     have hi':i+1<width.eval (rawTuple x).length+1:=by omega
     simp only [valuationTruth,show i+1≠0 by omega,if_false,hi',if_true,Nat.add_sub_cancel]
     exact padded_bit d w i
   rw [List.getElem_take,List.getElem_drop]
   rw [List.getElem?_eq_getElem he,List.getElem?_eq_getElem h2] at hc
   simpa [Nat.add_comm] using hc

/-- Exact actual generated marked word, not only the numeric sum. -/
theorem valuationLift_word {n k} (tm : TM k) (width time : Polynomial)
 (x : Args n) (w : Nat) (h : w.size≤width.eval (rawTuple x).length) :
 evalTerm (valuationTerm tm width time) (push w x)=markedWord (valuationWord tm width time x w) := by
 rw [valuationTerm_exact tm width time x w h,markedWord,←bitPayload_list,valuationWord_length]
 congr 1
 apply bitPayload_congr
 intro i hi
 have he : i<(valuationWord tm width time x w).length := by rw [valuationWord_length];exact hi
 have hB:=valuationWord_bit tm width time x w i he
 dsimp only at hB
 apply Bool.eq_iff_iff.mpr
 rw [decide_eq_true_eq]
 exact hB.symm

/-- Actual represented lift for arbitrary tuple and witness sequences.
Only a large-set fixed-width bound is needed; no explicit bit-query P
deciders and no witness-representation oracle occur. -/
theorem valuationLift_rep (U : Ultrafilter Nat) {n k} (tm : TM k) (width time : Polynomial)
 (r : Fin n→Nat→Nat) (hr : ∀ j,ATG.AdviceNative2431.represented U (r j))
 (w : Nat→Nat) (hw : ATG.AdviceNative2431.represented U w)
 (h : ∀ᶠ m in (U : Filter Nat), (w m).size≤width.eval (rawTuple (fun j=>r j m)).length) :
 ATG.AdviceNative2431.represented U (fun m=>markedWord (valuationWord tm width time (fun j=>r j m) (w m))) := by
 let rr : Fin (n+1)→Nat→Nat := Fin.cases w r
 have hh:∀ j,ATG.AdviceNative2431.represented U (rr j) := by
   intro j;cases j using Fin.cases
   · exact hw
   · exact hr _
 have hrep := (ATG.AdviceNative2431.fullHull U).term_rep (valuationTerm tm width time) rr hh
 apply ATG.AdviceNative2431.represented_equiv U hrep
 apply h.mono
 intro m hm
 have he : (fun j=>rr j m)=push (w m) (fun j=>r j m) := by funext j;cases j using Fin.cases <;>rfl
 rw [he,valuationLift_word tm width time _ _ hm]

/-- Unconditional represented numerical lift, including malformed or
oversized witnesses. Strict.liftRep can be instantiated with this total
formed operation; only lift_correct uses the fixed-width hypothesis. -/
theorem total_valuation_rep (U : Ultrafilter Nat) {n k} (tm : TM k) (width time : Polynomial)
 (r : Fin n→Nat→Nat) (hr : ∀ j,ATG.AdviceNative2431.represented U (r j))
 (w : Nat→Nat) (hw : ATG.AdviceNative2431.represented U w) :
 ATG.AdviceNative2431.represented U (fun m=>evalTerm (valuationTerm tm width time)
   (push (w m) (fun j=>r j m))) := by
 let rr : Fin (n+1)→Nat→Nat := Fin.cases w r
 have hh:∀ j,ATG.AdviceNative2431.represented U (rr j) := by
   intro j;cases j using Fin.cases
   · exact hw
   · exact hr _
 have hrep := (ATG.AdviceNative2431.fullHull U).term_rep (valuationTerm tm width time) rr hh
 convert hrep using 2
 congr 1
 funext j
 cases j using Fin.cases <;>rfl

#print axioms padded_bit
#print axioms valuationWord_prefix
#print axioms valuationLift_word
#print axioms valuationLift_rep
#print axioms total_valuation_rep
end
end G2444
