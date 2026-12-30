"""Derive the zero-initialized scan proof source from the previously checked
one-initialized scan proof by exact syntax adaptation (not an evaluator substitution).
The resulting Lean declarations independently check under historical Ax.
"""
from pathlib import Path
p=Path(__file__).resolve();base=p.parents[2]/'C2057_C2064/D2058/PaidPIND.lean';a=base.read_text()
def span(start,end):return a[a.index(start):a.index(end,a.index(start))]
s=span('theorem step_boolean_at','theorem subst_mul_hist')+span('theorem sub_even','theorem scanBase_sub')+span('theorem scan_pind_base','-- Actual G2036 proof and base receipts')+span('theorem scan_all_elim','theorem proof_scan_value_boolean')
for n in ['step_boolean_at','bool_even','bool_odd','sub_even','sub_odd','bool_halving','scanBoolean','scan_pind_base','scan_pind_step','paid_scan_boolean','scan_all_elim']:
 import re
 s=re.sub(r'\b'+n+r'\b','z_'+n,s)
s=s.replace('scanC','scanZ').replace('Ax.notation (.compose C1)','Ax.notation (.compose C0)').replace('scan_zero_rec h','scanZ_zero_rec h')
s=s.replace('have hf0 : Derives E (.eq (appY f z) C1)','have hf0 : Derives E (.eq (appY f z) C0)').replace('exact Derives.orR (eq_trans_obj (appY_congr f _ _ hzero) hf0)','exact Derives.orL (eq_trans_obj (appY_congr f _ _ hzero) hf0)')
s=s.replace('apply Derives.orR\n  simpa only [List.map_nil,subst,subst_const_one,pindBase','apply Derives.orL\n  simpa only [List.map_nil,subst,subst_const_zero,pindBase')
p.with_name('ZeroPIND.inc').write_text(s)
