import WidthRaw2461
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVIteration ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- The loop stores max completed-or-current stroke length and current
length in radix raw.size+1. The guard prevents marker/tail overread. -/
def widthStep : Code 3 :=
 let raw:Term 3:=.var 2
 let pos:Term 3:=.var 1
 let acc:Term 3:=.var 0
 let base:=succ (len raw)
 let m:=divTerm acc base
 let c:=modTerm acc base
 let c':=chooseT (eqT (tokTerm raw pos) (ATG.PaperII.FormedLiteral2445.constWord tokenStroke)) (succ c) z
 let m':=chooseT (ltT m c') c' m
 .compose (chooseT (ltT pos (len (tokenClock raw))) (add (mul m' base) c') acc)

def cappedTokens (raw:Nat) (j:Nat):List Word :=
 (List.range (min j ((raw/2).size/3))).map (tokWord raw)
def widthStage (raw j:Nat):Nat×Nat:=strokeScan (0,0) (cappedTokens raw j)
def radix (raw:Nat):Nat:=raw.size+1
def encPair (raw:Nat) (p:Nat×Nat):Nat:=p.1*radix raw+p.2

theorem widthStage_bound (raw j:Nat):
 (widthStage raw j).1≤min j ((raw/2).size/3) ∧
 (widthStage raw j).2≤min j ((raw/2).size/3) := by
 have hscan (ts:List Word) (st:Nat×Nat):
   (strokeScan st ts).1≤max st.1 st.2+ts.length ∧
   (strokeScan st ts).2≤max st.1 st.2+ts.length := by
   induction ts generalizing st with
   | nil=>simp [strokeScan,Nat.le_max_left,Nat.le_max_right]
   | cons t ts ih=>
     have h:=ih (strokeUpdate st t)
     have hm:max (strokeUpdate st t).1 (strokeUpdate st t).2≤max st.1 st.2+1:=by
       unfold strokeUpdate;split <;>simp_all <;>omega
     change (strokeScan (strokeUpdate st t) ts).1≤max st.1 st.2+(ts.length+1) ∧ (strokeScan (strokeUpdate st t) ts).2≤max st.1 st.2+(ts.length+1)
     exact ⟨by have := h.1;omega,by have := h.2;omega⟩
 simpa [widthStage,cappedTokens] using hscan (cappedTokens raw j) (0,0)

theorem widthStage_radix (raw j:Nat): (widthStage raw j).2<radix raw := by
 have h:=widthStage_bound raw j
 have hlen:(raw/2).size≤raw.size:=Nat.size_le_size (Nat.div_le_self _ _)
 unfold radix
 omega

theorem tokenClock_general {n} (raw:Term n) (x:Args n):
 (evalTerm (tokenClock raw) x).size=((evalTerm raw x)/2).size/3 := by
 unfold tokenClock
 rw [prefixTerm_exact,G2428.size_bits,ATG.AdviceNative2431.prefix_paid_length]
 · rw [divTerm_exact,numTerm_exact];rfl
 · rw [divTerm_exact,numTerm_exact,←G2428.size_bits]
   exact Nat.div_le_self _ _

theorem scan_step (raw j:Nat):
 widthStage raw (j+1)=
 if j<(raw/2).size/3 then strokeUpdate (widthStage raw j) (tokWord raw j) else widthStage raw j := by
 by_cases h:j<(raw/2).size/3
 · simp only [h,if_true,widthStage,cappedTokens,Nat.min_eq_left (by omega: j+1≤(raw/2).size/3),Nat.min_eq_left h.le,List.range_succ,List.map_append,List.map_cons,List.map_nil]
   rw [scan_append]
   rfl
 · simp [widthStage,cappedTokens,h,Nat.min_eq_right (by omega: (raw/2).size/3≤j),Nat.min_eq_right (by omega: (raw/2).size/3≤j+1)]

theorem encodePair_div (raw:Nat)(p:Nat×Nat)(hp:p.2<radix raw):
 encPair raw p/radix raw=p.1 := by
 unfold encPair
 rw [Nat.add_comm,Nat.mul_comm p.1 (radix raw),Nat.add_mul_div_left _ _ (by unfold radix;omega),Nat.div_eq_of_lt hp,Nat.zero_add]
theorem encodePair_mod (raw:Nat)(p:Nat×Nat)(hp:p.2<radix raw):
 encPair raw p%radix raw=p.2 := by
 unfold encPair
 rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hp]

theorem widthStep_exact (raw j:Nat):
 evalCode widthStep (stepArgs (encPair raw (widthStage raw j)) j (fun _=>raw)) =
 encPair raw (widthStage raw (j+1)) := by
 let p:=widthStage raw j
 let args:=stepArgs (n:=1) (encPair raw p) j (fun _=>raw)
 let base:Term 3:=succ (len (.var 2))
 let m:Term 3:=divTerm (.var 0) base
 let c:Term 3:=modTerm (.var 0) base
 let c':Term 3:=chooseT (eqT (tokTerm (.var 2) (.var 1)) (ATG.PaperII.FormedLiteral2445.constWord tokenStroke)) (succ c) z
 let m':Term 3:=chooseT (ltT m c') c' m
 have hb:evalTerm base args=radix raw:=rfl
 have hm:evalTerm m args=p.1:=by rw [divTerm_exact,hb]; exact encodePair_div _ _ (widthStage_radix _ _)
 have hc:evalTerm c args=p.2:=by rw [modTerm_exact,hb]; exact encodePair_mod _ _ (widthStage_radix _ _)
 have hclock:evalTerm (len (tokenClock (.var 2))) args=(raw/2).size/3:=tokenClock_general _ _
 have htok:evalTerm (tokTerm (.var 2) (.var 1)) args=markNum (tokWord raw j):=tokTerm_exact _ _ _
 have hl:evalTerm (ATG.PaperII.FormedLiteral2445.constWord tokenStroke:Term 3) args=markNum tokenStroke:=ATG.PaperII.FormedLiteral2445.constWord_exact _ _
 have hc':evalTerm c' args=(strokeUpdate p (tokWord raw j)).2:=by
   rw [chooseTerm_exact,eqT_value,htok,hl]
   change (if (if markNum (tokWord raw j)=markNum tokenStroke then 1 else 0)=0 then 0 else evalTerm c args+1)=_
   rw [hc]
   by_cases h:tokWord raw j=tokenStroke
   · simp [h,strokeUpdate]
   · have hn:markNum (tokWord raw j)≠markNum tokenStroke:=by
      intro h'
      apply h
      exact List.append_cancel_right (by simpa only [marked_bits] using congrArg Nat.bits h')
     simp [h,hn,strokeUpdate]
 have hm':evalTerm m' args=(strokeUpdate p (tokWord raw j)).1:=by
   rw [chooseTerm_exact,lt_exact,hm,hc']
   unfold strokeUpdate
   by_cases h:tokWord raw j=tokenStroke
   · by_cases hm:p.1<p.2+1
     · simp [h,boolNum_if,hm,show ¬p.2+1≤p.1 by omega,Nat.max_eq_right hm.le]
     · simp [h,boolNum_if,hm,show p.2+1≤p.1 by omega,Nat.max_eq_left (by omega:p.2+1≤p.1)]
   · simp [h,boolNum_if]
 change evalTerm (chooseT (ltT (.var 1) (len (tokenClock (.var 2)))) (add (mul m' base) c') (.var 0)) args=_
 rw [chooseTerm_exact,lt_exact,hclock]
 change (if boolNum (j<(raw/2).size/3)=0 then encPair raw p else evalTerm m' args*evalTerm base args+evalTerm c' args)=_
 rw [hm',hb,hc',scan_step]
 by_cases h:j<(raw/2).size/3 <;> simp [h,boolNum_if,p,encPair]

#print axioms widthStep_exact

def widthBound : Code 2 := .compose (mul (succ (len (.var 1))) (succ (len (.var 1))))
theorem boundPair (raw j:Nat):encPair raw (widthStage raw j)≤radix raw*radix raw := by
 have h:=widthStage_bound raw j
 have hlen:(raw/2).size≤raw.size:=Nat.size_le_size (Nat.div_le_self _ _)
 have ha:(widthStage raw j).1≤raw.size:=by omega
 have hb:(widthStage raw j).2≤raw.size:=by omega
 unfold encPair radix
 have hel:=Nat.mul_le_mul_right (raw.size+1) ha
 rw [show (raw.size+1)*(raw.size+1)=raw.size*(raw.size+1)+(raw.size+1) by rw [Nat.add_mul,Nat.one_mul]]
 omega

theorem widthIter_exact (raw c:Nat):
 evalCode (iterCode (.compose z) widthStep widthBound) (push c (fun _ : Fin 1=>raw))=
 encPair raw (widthStage raw c.size) := by
 have hs:∀ i,stage (.compose z) widthStep (fun _ :Fin 1=>raw) i=encPair raw (widthStage raw i):=by
   intro i
   induction i with
   | zero=>simp [stage,widthStage,cappedTokens,strokeScan,encPair];rfl
   | succ i ih=>
     change evalCode widthStep (stepArgs _ i (fun _ :Fin 1=>raw))=_
     rw [ih,widthStep_exact]
 rw [iter_eval,hs]
 intro d
 rw [hs]
 exact boundPair raw d.size

def widthTerm {n} (raw:Term n):Term n :=
 divTerm (.app (iterCode (.compose z) widthStep widthBound) ![tokenClock raw,raw]) (succ (len raw))

theorem cappedTokens_exact (f:CNF):
 cappedTokens (markNum (rawBody f)) ((rawBody f).length/3)=tokens f := by
 have hm:((markNum (rawBody f))/2).size=(rawBody f).length:=markClock _
 have ht:(rawBody f).length=3*(tokens f).length:=by rw [←tokens_exact,flatten_three_length _ (tokens_three f)]
 unfold cappedTokens
 rw [hm,Nat.min_self,ht,show 3*(tokens f).length/3=(tokens f).length by omega]
 apply List.ext_getElem
 · simp
 · intro i hi hi'
   simp only [List.getElem_map,List.getElem_range]
   rw [tokWord_chunk _ _ (by omega),←tokens_exact,three_chunk _ (tokens_three f) i hi']

theorem widthTerm_exact {n} (raw:Term n) (x:Args n) (f:CNF)
 (hr:evalTerm raw x=markNum (rawBody f)):
 evalTerm (widthTerm raw) x=formulaWidth f := by
 rw [widthTerm,divTerm_exact]
 change evalCode (iterCode (.compose z) widthStep widthBound)
   (fun i=>evalTerm (![tokenClock raw,raw] i) x)/(evalTerm raw x).size.succ=_
 have hargs:(fun i=>evalTerm (![tokenClock raw,raw] i) x)=push (evalTerm (tokenClock raw) x) (fun _ :Fin 1=>evalTerm raw x):=by
   funext i;cases i using Fin.cases with
   | zero=>rfl
   | succ i=>have hi:i=0:=Fin.eq_zero i;subst i;rfl
 rw [hargs,widthIter_exact,tokenClock_exact _ _ _ hr,hr]
 change encPair (markNum (rawBody f)) _ /radix (markNum (rawBody f))=_
 rw [encodePair_div _ _ (widthStage_radix _ _)]
 unfold widthStage
 rw [cappedTokens_exact,actual_width_scan]
#print axioms widthTerm_exact
end
end ATG.PaperII.RawGuard2461
