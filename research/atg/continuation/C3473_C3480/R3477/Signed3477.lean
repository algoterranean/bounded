import PaperII
import NativeERSound2537
namespace ATG.R3477
open ATG.PaperII
open NativeERSound2537 (Lit Clause Record Holds Satisfies DBBound)
def dbOf (f:CNF):List Clause:=
 f.map (fun c=>c.map (fun l=>(l.zeroBasedName+1,l.positive)))

-- The actual historical parser initializes the literal native ER record
-- checker. The proof word grammar and record operations are unchanged.
def histER(F p:Word):Bool:=
 match RawParser.parse F,NativeERSound2537.readProof p with
 | some f,some (rs,i)=>
   let db:=dbOf f
   let n:=NativeERSound2537.maxVar db
   if db.all (NativeERSound2537.bounded n) then
     match NativeERSound2537.run (n,db) rs with
     | some s=>s.2[i]? == some []
     | none=>false
   else false
 | _,_=>false

theorem histER_unsat {F p f}(hp:RawParser.parse F=some f)(hc:histER F p=true):
 ¬∃v,Satisfies v (dbOf f):=by
 unfold histER at hc
 simp only [hp] at hc
 cases he:NativeERSound2537.readProof p with
 | none=>simp [he] at hc
 | some pair=>
   obtain ⟨rs,i⟩:=pair
   simp only [he] at hc
   split at hc
   · rename_i hB
     cases hr:NativeERSound2537.run (NativeERSound2537.maxVar (dbOf f),dbOf f) rs with
     | none=>simp [hr] at hc
     | some st=>
       simp [hr] at hc
       have hbd:DBBound (NativeERSound2537.maxVar (dbOf f)) (dbOf f):=by
         intro c hm;exact List.all_eq_true.mp hB c hm
       exact NativeERSound2537.refutation_sound hr hbd hc
   · simp at hc

theorem semanticVerify_ER {f:CNF}{bits:Word}(h:semanticVerify f bits=true):
 Satisfies (fun j=>bits[j-1]?.getD false) (dbOf f):=by
 have hall : f.all (fun c=>c.any (litTrue bits))=true := (Bool.and_eq_true_iff.mp h).2
 intro c hc
 obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc
 obtain ⟨l,hl,hv⟩:=List.any_eq_true.mp (List.all_eq_true.mp hall d hd)
 refine ⟨(l.zeroBasedName+1,l.positive),List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
 unfold litTrue at hv
 cases he : bits[l.zeroBasedName]? with
 | none=>simp [he] at hv
 | some b=>simp [he] at hv;simpa [he] using hv

theorem histER_excludes_val (F p a:Word)(h:histER F p=true):RawParser.verify F a=false:=by
 cases hp:RawParser.parse F with
 | none=>simp [histER,hp] at h
 | some f=>
   cases hs:RawParser.verify F a
   · rfl
   · obtain ⟨bits,ha,g,hF,hsem⟩:=(RawParser.verify_iff F a).mp hs
     have hpg:RawParser.parse F=some g:=(RawParser.parse_iff F g).mpr hF
     have he: f=g:=Option.some.inj (hp.symm.trans hpg)
     subst g
     exact False.elim ((histER_unsat hp h) ⟨_,semanticVerify_ER hsem⟩)

-- Output packet is tag bit followed by the literal marked Val or ER word.
-- Malformed output never produces a sign.
def signCheck(F packet:Word):Option Bool:=
 match packet with
 | []=>none
 | true::w=>if RawParser.verify F w then some true else none
 | false::p=>if histER F p then some false else none

theorem sign_positive {F packet:Word}(h:signCheck F packet=some true):
 ∃w,packet=true::w∧RawParser.verify F w=true:=by
 cases packet with
 | nil=>simp [signCheck] at h
 | cons b w=>
   cases b <;> simp [signCheck] at h
   · exact ⟨w,rfl,h⟩

theorem sign_negative {F packet:Word}(h:signCheck F packet=some false):
 ∃p,packet=false::p∧histER F p=true∧∀a,RawParser.verify F a=false:=by
 cases packet with
 | nil=>simp [signCheck] at h
 | cons b w=>
   cases b <;> simp [signCheck] at h
   · exact ⟨w,rfl,h,fun a=>histER_excludes_val F w a h⟩

theorem sign_unique {F p q:Word}{b c:Bool}(hp:signCheck F p=some b)(hq:signCheck F q=some c):b=c:=by
 cases b <;> cases c <;> try rfl
 · obtain ⟨_,_,_,hn⟩:=sign_negative hp
   obtain ⟨w,_,hw⟩:=sign_positive hq
   rw [hn w] at hw;contradiction
 · obtain ⟨w,_,hw⟩:=sign_positive hp
   obtain ⟨_,_,_,hn⟩:=sign_negative hq
   rw [hn w] at hw;contradiction

#print axioms histER_unsat
#print axioms semanticVerify_ER
#print axioms histER_excludes_val
#print axioms sign_positive
#print axioms sign_negative
#print axioms sign_unique
end ATG.R3477
