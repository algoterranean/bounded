import LocalFrame2685
namespace ATG.PAResearch.L2685
open PNP.Meta.PA Primrec
open ATG.PAResearch.L2677 (unpair_PR)
set_option maxHeartbeats 1000000

def impParts (f:DFormula):Option (DFormula×DFormula):=
  if gnumDF f%5=1 then (unpair (gnumDF f/5)).bind (fun ab=>
    (decodeDF ab.1).bind (fun a=>(decodeDF ab.2).map (fun b=>(a,b)))) else none

theorem impParts_PR:Primrec impParts:=by
  have h:Primrec (fun p:Nat×Nat=> (decodeDF p.1).bind (fun a=>(decodeDF p.2).map (fun b=>(a,b)))):=
    option_bind (form_decode_PR.comp fst)
      (to₂ (option_map (form_decode_PR.comp (snd.comp fst)) (to₂ (Primrec.pair (snd.comp fst) snd))))
  exact Primrec.ite (Primrec.eq.comp (nat_mod.comp form_encode_PR (const 5)) (const 1))
    (option_bind (unpair_PR.comp (nat_div.comp form_encode_PR (const 5))) (h.comp snd).to₂)
    (const none)

theorem impParts_exact (f:DFormula):
    impParts f=match f with | .imp a b=>some (a,b) | _=>none:=by
  cases f with
  | eq a b=>simp [impParts,gnumDF]
  | imp a b=>
    unfold impParts
    unfold gnumDF
    have hm:(5*PNP.Meta.PA.pair (gnumDF a) (gnumDF b)+1)%5=1:=by omega
    have hd:(5*PNP.Meta.PA.pair (gnumDF a) (gnumDF b)+1)/5=PNP.Meta.PA.pair (gnumDF a) (gnumDF b):=by omega
    simp [hm,hd,unpair_pair,decodeDF_gnumDF]
  | neg f=>simp [impParts,gnumDF]
  | all f=>simp [impParts,gnumDF]
  | ex f=>simp [impParts,gnumDF]

#print axioms impParts_PR
#print axioms impParts_exact
end ATG.PAResearch.L2685
