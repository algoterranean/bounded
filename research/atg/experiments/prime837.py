"""Prime-power modular gate representation on Boolean Hamming weights."""
from math import comb

def main():
    total = 0
    for p in (2, 3, 5, 7):
        for e in range(1, 4):
            m = p**e
            for w in range(250):
                digits = [comb(w, p**j) % p for j in range(e)]
                assert sum(d*p**j for j,d in enumerate(digits)) == w % m
                for r in range(m):
                    rd = [r//p**j % p for j in range(e)]
                    value = 1
                    for d,s in zip(digits, rd):
                        value = value*(1-pow((d-s)%p,p-1,p)) % p
                    assert value == int(w % m == r)
                    total += 1
    print('prime-power residue identity:',total,'PASS')

if __name__ == '__main__':
    main()
