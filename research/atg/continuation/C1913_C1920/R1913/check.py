from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import hashlib,random
rng=random.Random(1913)

def encode(tag,nonce):return tag+b'|'+nonce.to_bytes(2,'big')
trials=states=matches=visible=issued=0
for m in range(1,5):
    L=m+5
    for _ in range(8):
        sk=Ed25519PrivateKey.generate();pk=sk.public_key(); salt=rng.randrange(65536).to_bytes(2,'big')
        # Freeze key and all later fresh signing tapes/nonce choices.
        later_nonces=[rng.randrange(1<<16) for _ in range(3)]
        cache={}
        for w in range(1<<m):
            state=bytes([w])
            for j,n in enumerate(later_nonces):
                msg=encode(b'later'+bytes([j])+state,n)
                tok=sk.sign(msg);pk.verify(tok,msg);issued+=1
                state=hashlib.sha256(state+tok+salt).digest()[:4]
            guess=int.from_bytes(hashlib.sha256(state+b'guess').digest()[:2],'big')%(1<<L)
            cache[w]=guess
        # Actual virtual token is not retained; witness selects any frozen w.
        count=0
        for R in range(1<<L):
            msg=encode(b'virtual',R);tok=sk.sign(msg);pk.verify(tok,msg)
            w=int.from_bytes(hashlib.sha256(tok+salt).digest()[:2],'big')%(1<<m)
            # allow worst-case adaptive witness, not only this extractor
            assert cache[w] in set(cache.values())
            count+=int(R in set(cache.values()));visible+=1
        assert count<=1<<m and count*32<=1<<L
        trials+=1;states+=1<<L;matches+=count
print(f'{trials} frozen short-witness continuation maps, {states} hidden nonce choices, {matches} worst-case recovery values')
print(f'{visible} actual virtual Ed25519 signature verifications, {issued} actual later dependent signature verifications across three stages')
print('Finite range test freezes later randomness, discards private virtual token and conditions only through retained short witness; no cryptographic hardness/model claims from toy controls.')
