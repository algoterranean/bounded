import TerminalScan2581
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open Arithmetic (feval push teval)
open PaperI.Native
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "G" => actualWordGraphs E H (expanded_beta A C0) (expanded_induction A C0) Q (expanded_length_laws A C0)

def numT : Nat→PATerm
  | 0=>.zero
  | k+1=>.succ (numT k)

theorem numT_eval (ρ:A.Env) (k:Nat):teval E ρ (numT k)=num A P k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change A.succ (teval E ρ (numT k))=num A P (k+1)
    rw [ih,num_succ A P]

def traceSizeT (q b n t:PATerm):PATerm :=
  .succ (.add (.mul (.add q (numT 2)) b)
    (.mul (.succ t)
      (.add (.add (.add (.add q (numT 2)) (.add n (numT 2)))
        (.mul (numT (tapes .decision)) (.succ t))) (.mul (numT (2*tapes .decision)) (.succ t)))))

theorem traceSizeT_eval (ρ:A.Env) (q b n t:PATerm):
    teval E ρ (traceSizeT q b n t)=traceSize A P (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ t):=by
  unfold traceSizeT traceSize traceRowSize
  simp only [Arithmetic.teval,numT_eval A P]
  rfl

-- If all metadata have their actual uniquely determined values, finite
-- existential scanner is exactly the old terminal predicate.
theorem fixed_scan_terminal (v:Bool) (e z d n l T Y:A.α)
    (hn:(M).length z=A.succ n) (hl:l=(M).length e)
    (hT:PowGraph A P (A.add n (twoA A)) d T)
    (hY:PowGraph A P (twoA A) (traceSize A P l l n T) Y):
    (∃q,leP A q l∧∃b,leP A b l∧∃t,leP A t T∧∃Z,ltP A Z Y∧terminalCell A P v e z n q b t Z)
    ↔ NumericTerminal A P v e z d := by
  rw [terminal_finite_exact A P]
  constructor
  · rintro ⟨q,hq,b,hb,t,ht,Z,hZ,hcell⟩
    subst l
    exact ⟨n,T,Y,hn,hT,hY,q,b,t,Z,hq,hb,ht,hZ,hcell⟩
  · rintro ⟨n',T',Y',hn',hT',hY',q,b,t,Z,hq,hb,ht,hZ,hcell⟩
    have hnn:n'=n :=(C0).inj _ _ (hn'.symm.trans hn)
    subst n'
    obtain ⟨u,hu,huq⟩:=pow_graph_total_unique A P (A.add n (twoA A)) d
    have hTT:T'=T:=(huq _ hT').trans (huq _ hT).symm
    subst T'
    subst l
    obtain ⟨w,hw,hwq⟩:=pow_graph_total_unique A P (twoA A) (traceSize A P ((M).length e) ((M).length e) n T)
    have hYY:Y'=Y:=(hwq _ hY').trans (hwq _ hY).symm
    subst Y'
    exact ⟨q,hq,b,hb,t,ht,Z,hZ,hcell⟩

-- Context output0,e1,z2,d3. Bind n,L,T,U,Y; final context
-- Y0,U1,T2,L3,n4,out5,e6,z7,d8.
def topMap : TS
  | 0=>.var 5
  | 1=>.var 4
  | 2=>.var 6
  | 3=>.var 7
  | 4=>.var 3
  | 5=>.var 2
  | _=>.var 0

def nonzeroTerminalD (v:Bool):DFormula:=
  .ex (.ex (.ex (.ex (.ex (dand
      (dand (dand (lenD (.var 7) (.succ (.var 4))) (lenD (.var 6) (.var 3)))
        (dand (powAt (.add (.var 4) twoT) (.var 8) (.var 2))
          (dand (.eq (.var 1) (traceSizeT (.var 3) (.var 3) (.var 4) (.var 2)))
            (powAt twoT (.var 1) (.var 0)))))
      (substF topMap (scanQ v)))))))

def terminalScanD (v:Bool):DFormula:=
  dor (dand (.eq (.var 2) .zero) (.eq (.var 0) .zero))
      (dand (.neg (.eq (.var 2) .zero)) (nonzeroTerminalD v))

def termInputEnv (o e z d:A.α):A.Env
  | 0=>o
  | 1=>e
  | 2=>z
  | _=>d

theorem nonzeroTerminalD_eval (v:Bool) (o e z d:A.α) (hz:z≠A.zero):
    feval E (termInputEnv A o e z d) (nonzeroTerminalD v)↔BoolRel A o (NumericTerminal A P v e z d) := by
  let ρ:=termInputEnv A o e z d
  unfold nonzeroTerminalD
  change (∃n l T U Y,feval E (push Y (push U (push T (push l (push n ρ))))) (dand _ _))↔_
  have hp (n l T U Y:A.α):feval E (push Y (push U (push T (push l (push n ρ)))))
      (powAt (.add (.var 4) twoT) (.var 8) (.var 2))↔PowGraph A P (A.add n (twoA A)) d T:=by
    rw [feval_expanded A C0,powAt_eval A P];rfl
  have hp' (n l T U Y:A.α):feval E (push Y (push U (push T (push l (push n ρ)))))
      (powAt twoT (.var 1) (.var 0))↔PowGraph A P (twoA A) U Y:=by
    rw [feval_expanded A C0,powAt_eval A P];rfl
  have hscan (n l T U Y:A.α):feval E (push Y (push U (push T (push l (push n ρ)))))
      (substF topMap (scanQ v))↔BoolRel A o
      (∃q,leP A q l∧∃b,leP A b l∧∃t,leP A t T∧∃Z,ltP A Z Y∧terminalCell A P v e z n q b t Z):=by
    rw [Arithmetic.substF_eval,scanQ_eval A P];rfl
  simp only [Arithmetic.dand_eval,lenD_graph E H Q G,hp,hp',hscan]
  change (∃n l T U Y,((A.succ n=(M).length z∧l=(M).length e)∧
    PowGraph A P (A.add n (twoA A)) d T∧_∧PowGraph A P (twoA A) U Y)∧_)↔_
  constructor
  · rintro ⟨n,l,T,U,Y,⟨⟨hn,hl⟩,ht,hu,hy⟩,hb⟩
    change U=teval E (push Y (push U (push T (push l (push n ρ))))) (traceSizeT (.var 3) (.var 3) (.var 4) (.var 2)) at hu
    rw [traceSizeT_eval A P] at hu
    change U=traceSize A P l l n T at hu
    rw [hu] at hy
    exact (boolRel_congr A _ (fixed_scan_terminal A P v e z d n l T Y hn.symm hl ht hy)).mp hb
  · intro hb
    obtain ⟨n,hn⟩:=highest_internal_exists E H (expanded_beta A C0) (expanded_induction A C0) Q (expanded_length_laws A C0) z hz
    have hn':A.succ n=(M).length z:=(G).len_exact _ _ |>.mp (Or.inr ⟨n,rfl,hn⟩)
    obtain ⟨T,hT,_⟩:=pow_graph_total_unique A P (A.add n (twoA A)) d
    let l:=(M).length e
    let U:=traceSize A P l l n T
    obtain ⟨Y,hY,_⟩:=pow_graph_total_unique A P (twoA A) U
    refine ⟨n,l,T,U,Y,⟨⟨hn',rfl⟩,hT,?_,hY⟩,?_⟩
    · change U=teval E (push Y (push U (push T (push l (push n ρ))))) (traceSizeT (.var 3) (.var 3) (.var 4) (.var 2))
      rw [traceSizeT_eval A P]
      rfl
    · exact (boolRel_congr A _ (fixed_scan_terminal A P v e z d n l T Y hn'.symm rfl hT hY)).mpr hb

theorem terminalScanD_eval (v:Bool) (o e z d:A.α):
    feval E (termInputEnv A o e z d) (terminalScanD v)↔BoolRel A o (NumericTerminal A P v e z d) := by
  classical
  unfold terminalScanD
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval]
  change ((z=A.zero∧o=A.zero)∨(z≠A.zero∧feval E (termInputEnv A o e z d) (nonzeroTerminalD v)))↔_
  by_cases hz:z=A.zero
  · have hn:=numeric_terminal_invalid_input A P v e z d hz
    subst z
    simp [BoolRel,hn]
  · simp only [hz,false_and,ne_eq,not_false_eq_true,true_and,false_or]
    exact nonzeroTerminalD_eval A P _ _ _ _ _ hz

#print axioms traceSizeT_eval
#print axioms terminalScanD_eval
end ATG.PAResearch.L2581
