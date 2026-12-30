import random,ef_signed as E
rng=random.Random(2538);pos=neg=0
for _ in range(30):
 n=rng.randrange(1,4);z=rng.randrange(1<<n)
 rows=[(m,E.N.S.dot(m,z)) for m in [rng.randrange(1<<n) for _ in range(rng.randrange(4))]]
 C=[tuple((j,rng.randrange(2)) for j in rng.sample(range(n),rng.randrange(n+1))) for _ in range(rng.randrange(1,5))]
 t=E.N.S.balanced(list(range(len(C))));src=E.encode_source(C,rows,n,0,t,len(C),16)
 assert E.source_word_ok(src)
 out=E.produce_word(src);assert E.good_word(src,out)
 raw,tag,p=E.unpack_result(out)
 truth=any(all(E.N.S.dot(m,x)==b for m,b in rows) and E.N.S.eval_cnf(C,x) for x in range(1<<n))
 assert tag==int(not truth)
 if tag:
    assert not E.check_ef(raw,p+b'\x01');neg+=1
 else:pos+=1
print('PASS random literal unary-wire signed producer',pos,'actual Val',neg,'actual EF proof; all independent exhaustive truth comparisons; malformed proof rejected.')
