import FormedLiteral2445
import ValuationLift
import Projection

namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVIteration ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
open ATG.PaperII.FormedConcat2445 ATG.PaperII.FormedLiteral2445
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def litTokens (l:Literal):List Word :=
 [if l.positive then tokenPos else tokenNeg]++List.replicate (l.zeroBasedName+1) tokenStroke++[tokenEnd]
def clauseTokens (c:List Literal):List Word :=
 [tokenOpen]++(c.map litTokens).flatten++[tokenClose]
def tokens (f:CNF):List Word := (f.map clauseTokens).flatten
def rawBody (f:CNF):Word := (f.map encodeClause).flatten

theorem litTokens_exact (l:Literal):(litTokens l).flatten=encodeLiteral l := by
 simp [litTokens,encodeLiteral,List.append_assoc]
theorem clauseTokens_exact (c:List Literal):(clauseTokens c).flatten=encodeClause c := by
 simp [clauseTokens,encodeClause,List.flatten_flatten,List.map_map,Function.comp_def,litTokens_exact,List.append_assoc]
theorem tokens_exact (f:CNF):(tokens f).flatten=rawBody f := by
 simp [tokens,rawBody,List.flatten_flatten,List.map_map,Function.comp_def,clauseTokens_exact]
theorem litTokens_three (l:Literal) : ∀ t∈litTokens l,t.length=3 := by
 intro t ht
 simp [litTokens] at ht
 rcases ht with rfl|(rfl|rfl) <;> cases l.positive <;>rfl
theorem clauseTokens_three (c:List Literal):∀ t∈clauseTokens c,t.length=3 := by
 intro t ht
 simp [clauseTokens] at ht
 rcases ht with rfl|(⟨l,hl,ht⟩|rfl)
 · rfl
 · exact litTokens_three l t ht
 · rfl
theorem tokens_three (f:CNF):∀ t∈tokens f,t.length=3 := by
 intro t ht
 obtain ⟨cs,hc,ht⟩:=List.mem_flatten.mp ht
 obtain ⟨c,_,rfl⟩:=List.mem_map.mp hc
 exact clauseTokens_three c t ht

def guardedToken (l:Literal) (t:Word):Word :=
 if t=tokenOpen then tokenOpen++encodeLiteral l else t

theorem litTokens_no_open (l:Literal):∀ t∈litTokens l,t≠tokenOpen := by
 intro t ht
 simp [litTokens] at ht
 rcases ht with rfl|(rfl|rfl) <;> cases l.positive <;>decide

theorem guard_litTokens (l k:Literal):
 ((litTokens k).map (guardedToken l)).flatten=encodeLiteral k := by
 have h:List.map (guardedToken l) (litTokens k)=litTokens k := by
   calc
    _ = (litTokens k).map id := List.map_congr_left (fun t ht=>by simp [guardedToken,litTokens_no_open k t ht])
    _ = _ := List.map_id _
   
 rw [h,litTokens_exact]
theorem guard_clauseTokens (l:Literal) (c:List Literal) :
 ((clauseTokens c).map (guardedToken l)).flatten=encodeClause (l::c) := by
 simp only [clauseTokens,List.map_append,List.map_cons,List.map_nil,List.flatten_append,
   List.flatten_cons,List.flatten_nil,List.append_nil]
 rw [show guardedToken l tokenOpen=tokenOpen++encodeLiteral l by simp [guardedToken]]
 rw [show guardedToken l tokenClose=tokenClose by simp [guardedToken,tokenClose,tokenOpen]]
 have h:(((c.map litTokens).flatten).map (guardedToken l)).flatten=(c.map encodeLiteral).flatten := by
   induction c with
   | nil=>rfl
   | cons a c ih=>
     simp only [List.map_cons,List.flatten_cons,List.map_append,List.flatten_append]
     rw [guard_litTokens,ih]
 rw [h]
 simp [encodeClause,List.append_assoc]
theorem guard_tokens (l:Literal) (f:CNF) :
 ((tokens f).map (guardedToken l)).flatten=rawBody (f.map (List.cons l)) := by
 induction f with
 | nil=>rfl
 | cons c f ih =>
   simpa [tokens,rawBody,List.map_cons,List.flatten_cons,List.map_append,List.flatten_append,
     guard_clauseTokens] using congrArg (fun x=>encodeClause (l::c)++x) ih

theorem flatten_three_length (ts:List Word) (h:∀ t∈ts,t.length=3):
 ts.flatten.length=3*ts.length := by
 induction ts with
 | nil=>rfl
 | cons t ts ih=>simp [h t (by simp),ih (fun t ht=>h t (by simp [ht]))];omega

theorem three_chunk (ts:List Word) (h:∀ t∈ts,t.length=3) (i:Nat) (hi:i<ts.length):
 (ts.flatten.drop (3*i)).take 3=ts[i] := by
 induction ts generalizing i with
 | nil=>simp at hi
 | cons t ts ih =>
   have ht:=h t (by simp)
   cases i with
   | zero=>
     simp only [List.flatten_cons,Nat.mul_zero,List.drop_zero,List.getElem_cons_zero]
     rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
   | succ i =>
     simp only [List.flatten_cons,List.getElem_cons_succ]
     rw [show 3*(i+1)=t.length+3*i by omega,←List.drop_drop]
     simp only [List.drop_left]
     exact ih (fun u hu=>h u (by simp [hu])) i (by simp at hi;omega)
#print axioms guard_tokens
#print axioms three_chunk

theorem decode_dropN (s:Word) (i:Nat):decodeBits (s.drop i)=decodeBits s/2^i := by
 induction i generalizing s with
 | zero=>simp
 | succ i ih=>rw [show i+1=1+i by omega,←List.drop_drop,ih,decode_drop_one,pow_add,←Nat.div_div_eq_div_mul];rfl

def tokNum (u i:Nat):Nat := (u/2^(3*i))%8
def tokWord (u i:Nat):Word := paddedBits 3 (tokNum u i)

theorem tokNum_lt (u i:Nat):tokNum u i<8:=Nat.mod_lt _ (by decide)
theorem tokWord_length (u i:Nat):(tokWord u i).length=3 := 
 paddedBits_length _ _ (Nat.size_le.mpr (tokNum_lt u i))
theorem tokWord_mark (u i:Nat):markNum (tokWord u i)=8+tokNum u i :=
 paddedBits_mark _ _ (Nat.size_le.mpr (tokNum_lt u i))
theorem marked_bits (s:Word):(markNum s).bits=s++[true]:=by rw [←mark_eq,markedWord_bits]

theorem tokWord_chunk (s:Word) (i:Nat) (hi:3*i+3≤s.length):
 tokWord (markNum s) i=(s.drop (3*i)).take 3 := by
 have hlen:((s.drop (3*i)).take 3).length=3:=by simp [List.length_take,List.length_drop,Nat.min_eq_left (by omega:3≤s.length-3*i)]
 have hnum:decodeBits ((s.drop (3*i)).take 3)=tokNum (markNum s) i := by
   unfold tokNum
   have hd:markNum s=decodeBits (s++[true]) := by
     rw [←decode_bits (markNum s),←mark_eq,markedWord_bits]
   rw [hd]
   have he:((s++[true]).drop (3*i)).take 3=(s.drop (3*i)).take 3 := by
     rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp;omega)]
   rw [←he,decode_take,decode_dropN]
   rfl
 have hm:markNum (tokWord (markNum s) i)=markNum ((s.drop (3*i)).take 3) := by
   rw [tokWord_mark,←hnum,←mark_eq,markedWord,hlen]
   rfl
 have hb:=congrArg Nat.bits hm
 simp only [marked_bits] at hb
 exact List.append_cancel_right hb

def tokTerm {n} (raw idx:Term n):Term n :=
 add (numTerm 8) (modTerm (ms raw (mul (numTerm 3) idx)) (numTerm 8))

theorem tokTerm_exact {n} (raw idx:Term n) (x:Args n):
 evalTerm (tokTerm raw idx) x=markNum (tokWord (evalTerm raw x) (evalTerm idx x)) := by
 rw [tokWord_mark]
 change evalTerm (numTerm 8) x+evalTerm (modTerm (ms raw (mul (numTerm 3) idx)) (numTerm 8)) x=_
 rw [numTerm_exact,modTerm_exact,numTerm_exact]
 change 8+(evalTerm raw x/2^(evalTerm (numTerm 3) x*evalTerm idx x))%8=_
 rw [numTerm_exact];rfl

def guardRow {n} (raw name positive cap:Term n):Code (n+1) :=
 let tok:=tokTerm (liftTerm raw) (.var 0)
 let lit:=literalTerm (liftTerm name) (liftTerm positive) (liftTerm cap)
 .compose (chooseT (eqT tok (constWord tokenOpen))
    (appendT tok lit) tok)

theorem guardRow_exact {n} (raw name positive cap:Term n) (x:Args n)
 (hcap:evalTerm name x+1≤(evalTerm cap x).size) (i:Nat):
 evalCode (guardRow raw name positive cap) (push i x)=
 markNum (guardedToken ⟨evalTerm name x,decide (evalTerm positive x≠0)⟩ (tokWord (evalTerm raw x) i)) := by
 let tok:=tokTerm (liftTerm raw) (.var 0)
 let lit:=literalTerm (liftTerm name) (liftTerm positive) (liftTerm cap)
 let t:=tokWord (evalTerm raw x) i
 have ht:evalTerm tok (push i x)=markNum t := by rw [tokTerm_exact,lift_exact];rfl
 have hl:evalTerm lit (push i x)=markNum (encodeLiteral ⟨evalTerm name x,decide (evalTerm positive x≠0)⟩) := by
   rw [literalTerm_exact _ _ _ _ (by rw [lift_exact,lift_exact];exact hcap),lift_exact,lift_exact]
 have hop:evalTerm (constWord tokenOpen :Term (n+1)) (push i x)=markNum tokenOpen:=constWord_exact _ _
 change evalTerm (chooseT (eqT tok (constWord tokenOpen)) (appendT tok lit) tok) (push i x)=_
 rw [chooseTerm_exact,eqT_value,ht,hop]
 by_cases h:t=tokenOpen
 · rw [h,if_pos rfl,if_neg (by decide),appendT_exact _ _ _ _ _ ht hl]
   change markNum (t++encodeLiteral _) = markNum (guardedToken _ t)
   simp [guardedToken,h]
 · have hne:markNum t≠markNum tokenOpen:=by
     intro he
     apply h
     have hb:=congrArg Nat.bits he
     simp only [marked_bits] at hb
     exact List.append_cancel_right hb
   rw [if_neg hne,if_pos rfl]
   change markNum t=markNum (guardedToken _ t)
   simp [guardedToken,h]

#print axioms tokTerm_exact
#print axioms tokWord_chunk
#print axioms guardRow_exact
def tokenClock {n} (raw:Term n):Term n :=
 prefixTerm (wordClock raw) (divTerm (len (wordClock raw)) (numTerm 3))
theorem tokenClock_exact {n} (raw:Term n) (x:Args n) (s:Word)
 (hs:evalTerm raw x=markNum s):
 (evalTerm (tokenClock raw) x).size=s.length/3 := by
 unfold tokenClock
 rw [prefixTerm_exact,G2428.size_bits,ATG.AdviceNative2431.prefix_paid_length]
 · rw [divTerm_exact,numTerm_exact]
   change (evalTerm (wordClock raw) x).size/3=_
   rw [wordClock_exact _ _ _ hs]
 · rw [divTerm_exact,numTerm_exact,←G2428.size_bits]
   change (evalTerm (wordClock raw) x).size/3≤(evalTerm (wordClock raw) x).size
   exact Nat.div_le_self _ _
def guardBound {n} (cap:Term n):Term n:=addClock (cClock 9) (mulClock (cClock 3) cap)
theorem guardBound_exact {n} (cap:Term n) (x:Args n):
 (evalTerm (guardBound cap) x).size=9+3*(evalTerm cap x).size := by
 rw [guardBound,addClock_exact,cClock_exact,mulClock_exact,cClock_exact]

theorem literal_length_exact (l:Literal):(encodeLiteral l).length=6+3*(l.zeroBasedName+1) := by
 unfold encodeLiteral
 rw [List.length_append,List.length_append]
 have h : ((List.replicate (l.zeroBasedName+1) tokenStroke).flatten).length=3*(l.zeroBasedName+1) :=
  (flatten_three_length _ (by intro t ht;have hh:=List.eq_of_mem_replicate ht;rw [hh];rfl)).trans (by simp)
 rw [h];cases l.positive <;>simp [tokenPos,tokenNeg,tokenEnd] <;>omega

theorem guardRow_bound {n} (raw name positive cap:Term n) (x:Args n)
 (hcap:evalTerm name x+1≤(evalTerm cap x).size) (i:Nat):
 (guardedToken ⟨evalTerm name x,decide (evalTerm positive x≠0)⟩ (tokWord (evalTerm raw x) i)).length
 ≤ (evalTerm (guardBound cap) x).size:=by
 rw [guardBound_exact]
 unfold guardedToken
 split
 · rw [List.length_append,literal_length_exact];change 3+(6+3*(evalTerm name x+1))≤_;omega
 · rw [tokWord_length];omega

def guardTerm {n} (raw name positive cap:Term n):Term n :=
 concatTerm (guardRow raw name positive cap) (tokenClock raw) (guardBound cap)

theorem rowStream_matches (R:Nat→Word) (ts:List Word) (h:∀ i (hi:i<ts.length),R i=ts[i]):
 rowStream R ts.length=ts.flatten := by
 induction ts using List.reverseRecOn with
 | nil=>rfl
 | append_singleton xs t ih=>
   rw [List.length_append,List.length_singleton,rowStream,ih]
   · rw [h _ (by simp),List.getElem_append_right (by simp)]
     simp
   · intro i hi
     rw [h _ (by simp;omega),List.getElem_append_left hi]

theorem guardTerm_exact {n} (raw name positive cap:Term n) (x:Args n) (f:CNF)
 (hr:evalTerm raw x=markNum (rawBody f)) (hcap:evalTerm name x+1≤(evalTerm cap x).size):
 evalTerm (guardTerm raw name positive cap) x =
 markNum (rawBody (f.map (List.cons ⟨evalTerm name x,decide (evalTerm positive x≠0)⟩))) := by
 let l:Literal:=⟨evalTerm name x,decide (evalTerm positive x≠0)⟩
 let R:=fun i=>guardedToken l (tokWord (evalTerm raw x) i)
 have he:=concatTerm_exact (guardRow raw name positive cap) (tokenClock raw) (guardBound cap) x R
     (guardRow_exact _ _ _ _ _ hcap) (guardRow_bound _ _ _ _ _ hcap)
 unfold guardTerm
 rw [he,tokenClock_exact _ _ _ hr,←tokens_exact,flatten_three_length _ (tokens_three f)]
 rw [show 3*(tokens f).length/3=(tokens f).length by omega]
 rw [←List.length_map (f:=guardedToken l) (as:=tokens f),rowStream_matches R _]
 · rw [guard_tokens]
 · intro i hi
   have hi':i<(tokens f).length:=by simpa using hi
   have hlen:3*i+3≤(rawBody f).length:=by rw [←tokens_exact,flatten_three_length _ (tokens_three f)];omega
   simp only [R,hr,List.getElem_map]
   rw [tokWord_chunk _ _ hlen,←tokens_exact,three_chunk _ (tokens_three f) _ hi']

#print axioms guardTerm_exact
end
end ATG.PaperII.RawGuard2461
