import PNP.TM.MarkedFieldMirror

/-! Copy row, symbol and action values from a persistent mixed-field bank.
The first two copies become new fields; the action copy occupies the final
accumulator. Thus no spare accumulator delimiter remains outside the stack. -/
namespace PNP.TM.ThreeIndexCopy

open PNP.Strings PNP.Complexity MarkedFieldOutput FixedFrameScan

def beforeQ (s a : Nat) (output : List Symbol) := unary [a]++[output,[]]++unary [s]
def afterQ (preceding : List (List Symbol)) (middle : List Symbol) := preceding++[middle]
def beforeS (a : Nat) (output : List Symbol) := unary [a]++[output,[]]
def afterS (q : Nat) (preceding : List (List Symbol)) (middle : List Symbol) :=
  unary [q]++preceding++[middle]++unary [q]
def afterA (q s : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) :=
  [output,[]]++unary [s,q]++preceding++[middle]++unary [q,s]
def bank (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) :=
  beforeQ s a output++unary [q]++afterQ preceding middle

def tail : TM 185 := seq (MarkedFieldCopy.append 3 8) (MarkedFieldCopy.machine 0 12)
def machine : TM 297 := seq (MarkedFieldCopy.append 4 6) tail

def runtime (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) :=
  MarkedFieldCopy.appendRuntime (beforeQ s a output) (afterQ preceding middle) q 0+
  MarkedFieldCopy.appendRuntime (beforeS a output) (afterS q preceding middle) s 0+
  MarkedFieldCopy.runtime [] (afterA q s preceding middle output) a 0 0

theorem run (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) (spare : Nat)
    (left right : List Symbol) (hlen : preceding.length = 5) (hp : Clean preceding)
    (hm : ∀ x ∈ middle, x ≠ .mark) (ho : ∀ x ∈ output, x ≠ .mark) :
    ∃ k, k ≤ runtime q s a preceding middle output ∧
      steps machine ⟨.running machine.start,tape (bank q s a preceding middle output)
        (RemoteAdd.suffix 0 [] (q+s+a+spare+3) right) left⟩ k =
        ⟨.halted .accept,tape (bank q s a preceding middle output++unary [q,s])
          (RemoteAdd.suffix a [] (spare+1) right) left⟩ := by
  have hc : Clean [output,[]] := by
    intro f hf x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact ho x hx
    · cases hx
  have hm' : Clean [middle] := by
    intro f hf x hx; have hf' := List.mem_singleton.mp hf; subst f; exact hm x hx
  have hq0 : (beforeQ s a output).length = 4 := by simp [beforeQ,unary_length]
  have hq1 : (afterQ preceding middle).length = 6 := by simp [afterQ,hlen]
  have hs0 : (beforeS a output).length = 3 := by simp [beforeS,unary_length]
  have hs1 : (afterS q preceding middle).length = 8 := by simp [afterS,unary_length,hlen]
  have ha1 : (afterA q s preceding middle output).length = 12 := by simp [afterA,unary_length,hlen]
  obtain ⟨i,hi,ht⟩ := MarkedFieldCopy.append_run (beforeQ s a output) (afterQ preceding middle) q []
    (s+a+spare+1) left right
    (clean_append (clean_append (unary_clean _) hc) (unary_clean _)) (clean_append hp hm')
  rw [hq0,hq1] at ht
  obtain ⟨j,hj,hu⟩ := MarkedFieldCopy.append_run (beforeS a output) (afterS q preceding middle) s []
    (a+spare) left right (clean_append (unary_clean _) hc)
    (clean_append (clean_append (clean_append (unary_clean _) hp) hm') (unary_clean _))
  rw [hs0,hs1] at hu
  obtain ⟨l,hl,hv⟩ := MarkedFieldCopy.run [] (afterA q s preceding middle output) a 0 [] spare left right
    (by intro f hf; cases hf)
    (clean_append (clean_append (clean_append (clean_append hc (unary_clean _)) hp) hm') (unary_clean _))
  rw [ha1] at hv
  have hbank : beforeQ s a output++List.replicate q .one::afterQ preceding middle = bank q s a preceding middle output := by
    simp only [bank,unary,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.append_assoc]
  have hsecond : beforeS a output++List.replicate s .one::afterS q preceding middle =
      bank q s a preceding middle output++unary [q] := by
    simp only [bank,beforeQ,beforeS,afterQ,afterS,unary,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.append_assoc]
  have hthird : List.replicate a .one::afterA q s preceding middle output =
      bank q s a preceding middle output++unary [q,s] := by
    simp only [bank,beforeQ,afterQ,afterA,unary,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.append_assoc]
  rw [hbank] at ht
  rw [hsecond] at hu
  have he : (bank q s a preceding middle output++unary [q])++[List.replicate s .one] =
      bank q s a preceding middle output++unary [q,s] := by
    simp only [unary,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.append_assoc]
  rw [he] at hu
  simp only [List.length_nil,List.nil_append,Nat.zero_add,List.length_nil,hthird] at hv
  have hqcap : q+(s+a+spare+1)+2 = q+s+a+spare+3 := by omega
  have hscap : s+(a+spare)+2 = s+a+spare+1+1 := by omega
  rw [hqcap] at ht
  rw [hscap] at hu
  obtain ⟨b,hb,hb'⟩ := seq_bounded_runs (MarkedFieldCopy.append 3 8) (MarkedFieldCopy.machine 0 12) _ _ _ j l .accept hu hv
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (MarkedFieldCopy.append 4 6) tail _ _ _ i b .accept ht hb'
  exact ⟨k,by simp only [runtime,List.length_nil] at *; omega,hr⟩

def polynomial : Polynomial := [36,59,12]

theorem runtime_le (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) (n : Nat)
    (hlen : preceding.length = 5)
    (h : q+s+a+volume preceding+middle.length+output.length+11 ≤ n) :
    runtime q s a preceding middle output ≤ polynomial.eval (2*n+2) := by
  have hq := MarkedFieldCopy.appendRuntime_le (beforeQ s a output) (afterQ preceding middle) q 0 (2*n+2)
  have hs := MarkedFieldCopy.appendRuntime_le (beforeS a output) (afterS q preceding middle) s 0 (2*n+2)
  have ha := MarkedFieldCopy.runtime_le [] (afterA q s preceding middle output) a 0 0 (2*n+2)
  have hq' : volume (beforeQ s a output)+(beforeQ s a output).length+q+volume (afterQ preceding middle)+
      (afterQ preceding middle).length+0 ≤ 2*n+2 := by
    simp only [beforeQ,afterQ,volume_append,unary_volume,unary_length,volume_cons,show volume [] = 0 by rfl,
      List.length_append,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,hlen]; omega
  have hs' : volume (beforeS a output)+(beforeS a output).length+s+volume (afterS q preceding middle)+
      (afterS q preceding middle).length+0 ≤ 2*n+2 := by
    simp only [beforeS,afterS,volume_append,unary_volume,unary_length,volume_cons,show volume [] = 0 by rfl,
      List.length_append,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,hlen]; omega
  have ha' : volume []+([] : List (List Symbol)).length+a+volume (afterA q s preceding middle output)+
      (afterA q s preceding middle output).length+0+0 ≤ 2*n+2 := by
    simp only [afterA,volume_append,unary_volume,unary_length,volume_cons,show volume [] = 0 by rfl,
      List.length_append,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,hlen]; omega
  have h1 := hq hq'
  have h2 := hs hs'
  have h3 := ha ha'
  have he : polynomial.eval (2*n+2) =
      MarkedFieldCopy.appendPolynomial.eval (2*n+2)+MarkedFieldCopy.appendPolynomial.eval (2*n+2)+MarkedFieldCopy.polynomial.eval (2*n+2) := by
    have hp : polynomial = Polynomial.add MarkedFieldCopy.appendPolynomial
        (Polynomial.add MarkedFieldCopy.appendPolynomial MarkedFieldCopy.polynomial) := rfl
    rw [hp,Polynomial.eval_add,Polynomial.eval_add]
    omega
  rw [runtime,he]
  omega

end PNP.TM.ThreeIndexCopy
