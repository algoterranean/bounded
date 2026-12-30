from affine_er import *
for m in (3,4,8,16):
 C,rows,n,h=fixture(m)
 # Core is satisfiable independently of affine rows: each edge uses fresh copies
 x=sum(1<<(2*i+1) for i in range(m) if i==m-1)
 assert S.eval_cnf(C,x)
 core=raw(C+[ ((n-1,0),(n-1,1)) ])
 assert S.ctx["Q"].val(core,bytes(S.ctx['Q'].mark(tuple((x>>i)&1 for i in range(n)))))
 root,forms,free,clause_of,d,B=info(C,rows,n,h)
 assert root.count[()]==0
 try:info(C,rows,n,h,cap=B-1)
 except S.TooWide:pass
 else:raise AssertionError("unpaid cap accepted")
 C,rows,n,h=fixture(m,inconsistent=False)
 root,forms,free,clause_of,d,B=info(C,rows,n,h)
 assert root.count[()]<<(d-len(root.U))==64
 rr,piv=S.projection(rows,n,h);S.lift(C,rows,n,h,rr,piv,0)
 print('PASS core SAT, projected cycle UNSAT, consistent control count 64 and actual Val; m',m,'free',d,'B',B)
