import InitSelector2453
namespace ATG.PaperII.InitSelector2453
open PNP.TM PNP.Strings PNP.Complexity G2444 ATG.C2438
open ATG.PaperII.TMLocal2445
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem initPortNat (k B d inputLen f : Nat) :
 initPortNum k B d inputLen f<d+1 := initPortNum_bound _ _ _ _ _

/-- Right-stack cells correspond exactly to input symbols after the head. -/
theorem right_init_symbol (k : Nat) (tm : TM k) (raw : BitString) (j : Nat) :
 ((initConfig tm raw).tape.right[j]?.getD .blank) =
 (raw[j+1]?.map bitToSymbol).getD .blank := by
 cases raw with
 | nil => simp [initConfig,initTape]
 | cons b r => simp [initConfig,initTape,List.getElem?_map]

theorem head_init_symbol (k : Nat) (tm : TM k) (raw : BitString) :
 (initConfig tm raw).tape.head=(raw[0]?.map bitToSymbol).getD .blank := by
 cases raw <;>rfl

theorem append_observed {a b c : BitString} {j : Nat} (hl:b.length=c.length)
 (h:∀ i, i<b.length→j=a.length+i→b[i]?=c[i]?) :
 (a++b)[j]?=(a++c)[j]? := by
 by_cases hj:j<a.length
 · rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
 · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
   by_cases hlt:j-a.length<b.length
   · exact h _ hlt (by omega)
   · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

def selected (d : Nat) (cert : BitString) (i : Fin (d+1)) : Bool :=
 if i.val=0 then true else cert[i.val-1]?.getD false

def initialPort (k B d : Nat) (s : BitString) (f : Fin (fieldCount k B)) : Fin (d+1) :=
 ⟨initPortNum k B d s.length f.val,initPortNum_bound _ _ _ _ _⟩

def initialBit {k B d : Nat} (tm : TM k) (s : BitString) (f : Fin (fieldCount k B)) (b : Bool) : Bool :=
 decide (rowTruth B (initConfig tm (encodeSD s
    (syntheticCert d (initPortNum k B d s.length f.val) b))) f.val)

theorem selected_cert_equal {k B d : Nat} (s cert : BitString) (hc:cert.length=d)
 (f : Fin (fieldCount k B)) :
 let p:=initialPort k B d s f
 let c:=syntheticCert d p.val (selected d cert p)
 (encodeSD s cert)[(f.val-rightBase k B)/4+1]?=(encodeSD s c)[(f.val-rightBase k B)/4+1]? ∨
 f.val<rightBase k B := by
 dsimp only
 by_cases hR:f.val<rightBase k B
 · exact Or.inr hR
 · left
   let pos:=(f.val-rightBase k B)/4+1
   let p:=initialPort k B d s f
   let c:=syntheticCert d p.val (selected d cert p)
   have hs:(dbl s++[false,true]).length=2*s.length+2:=by simp [dbl_length]
   have e (a:BitString):encodeSD s a=(dbl s++[false,true])++a:=by simp [encodeSD]
   rw [e,e]
   apply append_observed (by simp [c,syntheticCert,hc])
   intro i hi he
   change pos=(dbl s++[false,true]).length+i at he
   rw [hs] at he
   have hp:p.val=i+1:=by
     change initPortNum k B d s.length f.val=i+1
     unfold initPortNum
     dsimp only
     have hh:rightBase k B≤f.val:=by omega
     have h1:2*s.length+2≤pos:=by omega
     have h2:pos<2*s.length+2+d:=by omega
     rw [if_pos ⟨hh,h1,h2⟩]
     change pos-(2*s.length+2)+1=i+1
     omega
   have hc' : i<c.length := by simpa [c,syntheticCert,hc] using hi
   rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hc']
   congr 1
   simp [c,syntheticCert,selected,hp]
   rw [List.getElem?_eq_getElem hi]
   simp

theorem initial_exact_real {k B d : Nat} (tm : TM k) (s cert : BitString)
 (hc:cert.length=d) (f : Fin (fieldCount k B)) :
 initialBit (B:=B) (d:=d) tm s f (selected d cert (initialPort k B d s f)) =
 realRow (initConfig tm (encodeSD s cert)) f := by
 unfold initialBit realRow
 congr 1
 let c:=syntheticCert d (initPortNum k B d s.length f.val) (selected d cert (initialPort k B d s f))
 change rowTruth B (initConfig tm (encodeSD s c)) f.val = rowTruth B (initConfig tm (encodeSD s cert)) f.val
 unfold rowTruth
 by_cases h0:f.val<k+2
 · simp [h0,initConfig]
 · simp only [h0,if_false]
   by_cases h1:f.val<k+6
   · simp only [h1,if_true]
     rw [head_init_symbol,head_init_symbol]
     have ha : (encodeSD s c)[0]?=(encodeSD s cert)[0]? := by
       have e (a:BitString):encodeSD s a=(dbl s++[false,true])++a:=by simp [encodeSD]
       rw [e,e]
       exact append_observed (by simp [c,syntheticCert,hc]) (by intro i hi he; simp at he; omega)
     rw [ha]
   · simp only [h1,if_false]
     by_cases h2:f.val<k+6+4*B
     · simp [h2,initConfig]
       cases (encodeSD s c) <;> cases (encodeSD s cert) <;> rfl
     · simp only [h2,if_false]
       rw [right_init_symbol,right_init_symbol]
       obtain h|h:=selected_cert_equal (k:=k) (B:=B) s cert hc f
       · change (encodeSD s cert)[(f.val-(k+6+4*B))/4+1]?=(encodeSD s c)[(f.val-(k+6+4*B))/4+1]? at h
         rw [h]
       · exact False.elim (h2 h)
#print axioms initial_exact_real
end
end ATG.PaperII.InitSelector2453
