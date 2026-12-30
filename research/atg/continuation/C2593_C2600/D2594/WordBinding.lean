import FormedScan
namespace D2594
open NativeERSound2537 ATG.BinaryPVCut D2586 D2570

def boolNum (b:Bool):Nat:=if b then 1 else 0
def tokenList (w:Word)(i:Nat):Nat:=
  4*boolNum (w[3*i]?.getD false)+2*boolNum (w[3*i+1]?.getD false)+boolNum (w[3*i+2]?.getD false)

theorem tokens_exact {w:Word}{ts:List Nat}(h:tokens w=some ts):
  w.length=3*ts.length ∧ ∀ i t,ts[i]?=some t→tokenList w i=t:=by
  match w with
  | []=>simp [tokens] at h;subst ts;simp
  | [_]=>simp [tokens] at h
  | [_,_]=>simp [tokens] at h
  | a::b::c::w=>
    cases ht:tokens w with
    | none=>simp [tokens,ht] at h
    | some tail=>
      simp [tokens,ht] at h
      subst ts
      obtain ⟨hl,he⟩:=tokens_exact ht
      refine ⟨by simp;omega,?_⟩
      intro i t hs
      cases i with
      | zero=>
        simp at hs;subst t
        simp [tokenList,boolNum]
      | succ i=>
        have hh:=he i t (by simpa using hs)
        unfold tokenList at *
        rw [show 3*(i+1)=3*i+3 by omega,
            show 3*i+3+1=3*i+1+3 by omega,
            show 3*i+3+2=3*i+2+3 by omega]
        simpa using hh
termination_by w.length

theorem bit_bool (x j:Nat):D2562.bitAt x j=boolNum (x.bits[j]?.getD false):=by
  have h:=ATG.BinaryPVGrammarBits.rawBit_numeric x j
  change ((x.bits[j]?).getD false=true ↔ msp x j%2=1) at h
  unfold D2562.bitAt
  have hb:msp x j%2≤1:=by omega
  cases hx:x.bits[j]?.getD false
  · have h0:msp x j%2≠1:=by intro e;have hh:=h.mpr e;rw [hx] at hh;contradiction
    simp [boolNum,hx];omega
  · have hh:=h.mp hx
    simp [boolNum,hx,hh]

theorem unmark_payload {raw payload:Word}(h:unmark raw=some payload):
  payload=raw.dropLast:=by unfold unmark at h;split at h <;> simp_all

theorem word_token_exact (x:Nat)(payload:Word)(ts:List Nat)
    (hu:unmark x.bits=some payload)(ht:tokens payload=some ts):
    ∀ i t,ts[i]?=some t→wordToken x i=t:=by
  intro i t hi
  obtain ⟨hLen,hTok⟩:=tokens_exact ht
  have hlt:i<ts.length:=(List.getElem?_eq_some_iff.mp hi).choose
  have hdrop:=unmark_payload hu
  have hp:payload.length=x.bits.length-1:=by rw [hdrop,List.length_dropLast]
  have hbit (j:Nat)(hj:j<3*ts.length):
      D2562.bitAt x j=boolNum (payload[j]?.getD false):=by
    rw [bit_bool,hdrop,List.getElem?_dropLast,if_pos (by omega)]
  unfold wordToken
  rw [hbit (3*i) (by omega),hbit (3*i+1) (by omega),hbit (3*i+2) (by omega)]
  exact hTok i t hi

theorem wordTrace_scan (x s:Nat)(payload:Word)(ts:List Nat)
    (hu:unmark x.bits=some payload)(ht:tokens payload=some ts):
    ∀ j≤ts.length,wordTrace x s j=scan (B s) (ready 0 0 0) (ts.take j):=by
  intro j
  induction j with
  | zero=>intro _;rfl
  | succ j ih=>
    intro hj
    rw [wordTrace,ih (by omega),List.take_succ_eq_append_getElem (by omega),scan_append]
    change tokenStep (B s) (scan (B s) (ready 0 0 0) (ts.take j)) (wordToken x j)=_
    have he:ts[j]?=some ts[j]:=List.getElem?_eq_getElem (by omega)
    rw [word_token_exact x payload ts hu ht j _ he]
    rfl

theorem native_wordTrace {x:Nat}{db:List Clause}(h:parseRaw x.bits=some db)(s:Nat):
  ∃ ts:List Nat, x.size=3*ts.length+1 ∧
    wordTrace x s ts.length=ready (maxVar db) db.length (pack (B s) (db.map D2570.clauseMask)):=by
  obtain ⟨payload,ts,hu,ht,hscan⟩:=native_raw_scan h (B s)
  have htrace:=wordTrace_scan x s payload ts hu ht ts.length (by omega)
  rw [List.take_length,hscan] at htrace
  have hdrop:=unmark_payload hu
  have hl:payload.length=x.bits.length-1:=by rw [hdrop,List.length_dropLast]
  have htl:payload.length=3*ts.length:=(tokens_exact ht).1
  have hn:x.bits.length>0:=by
    unfold unmark at hu
    split at hu
    · rename_i hh
      by_contra h0
      have hx:x.bits=[]:=List.length_eq_zero_iff.mp (by omega)
      simp [hx] at hh
    · contradiction
  refine ⟨ts,?_,htrace⟩
  rw [←Nat.size_eq_bits_len];omega

#print axioms tokens_exact
#print axioms word_token_exact
#print axioms wordTrace_scan
#print axioms native_wordTrace
end D2594
