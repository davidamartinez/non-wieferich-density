"""Recompute the four blocks without the Lean shift argument, including singular denominators."""
from fractions import Fraction as F
from math import isqrt
from random import Random

def check(p):
    def reduce(x):
        assert x.denominator%p
        return x.numerator*pow(x.denominator,-1,p)%p
    indices=range(1,(p+1)//2)
    S={t for t in indices if 3*t>p and t%2==0}
    assert len(S)==p//4-p//6
    D={}
    for k in (1,2):
        for a in indices:
            v=D.get((k,a-2),0)
            for i in ({a,2-a} if a>1 else (1,)):
                v+=F(2,abs(2*i-1))**k-F(3,abs(3*i-1))**k
            D[k,a]=v
            if a in S:
                assert v.denominator%(p**k)==0
                assert reduce(v*p**k)==(-3**k)%p
            else:
                assert v.denominator%p
    q=(pow(2,p-1,p*p)-1)//p
    H=[sum(pow(j,-1,p) for j in indices if 3*j>p and j%2==e)%p for e in (0,1)]
    assert (H[1]-H[0]+q)%p==0
    def E(a,t):
        return pow(t+a,-1,p)-pow(t-a,-1,p)
    def O(a,t):
        return pow(t+a,-1,p)+pow(t-a,-1,p)
    counts=[0]*4
    flipped=[0]*4
    rng=Random(p)
    if p<=199:
        pairs=((a,b) for a in indices for b in indices)
    else:
        boundary={1,2,p//2,p//2-1,p//3-1,p//3,p//3+1,p//3+2,min(S),max(S)}
        pairs=sorted({(i,j) for i in boundary for j in boundary} | {(rng.choice(indices),rng.choice(indices)) for _ in range(500)})
    for a,b in pairs:
        k=D[2,a] if a==b else F(2*a,b*b-a*a)*(D[1,a]-D[1,b])
        actual=reduce(k*p**((a in S)+(b in S)))
        case=2*(a in S)+(b in S)
        counts[case]+=1
        if case==0:
            corr=0 if a==b else -4*a*(H[a%2]-H[b%2])*pow(b*b-a*a,-1,p)
            product=sum(E(a,t)*O(b,t) for t in S)
            target=product+corr
            wrong=product-corr
        else:
            if case==1: target=-3*E(a,b)
            elif case==2: target=3*O(b,a)
            else: target=-9*(a==b)
            wrong=-target
        assert target%p==actual,(p,a,b)
        flipped[case]+=wrong%p!=actual
    return counts,flipped
tests=[p for p in range(7,200) if all(p%d for d in range(2,isqrt(p)+1))]+[1093,3511]
runs=[check(p) for p in tests]
print('Primes checked:',len(tests),'(all entries for 7..199, sampled 1093 and 3511)')
for k,name in enumerate(('ordinary/ordinary','ordinary/exceptional','exceptional/ordinary','exceptional/exceptional')):
    print(name,sum(c[k] for c,f in runs),'passed,',sum(f[k] for c,f in runs),'sign errors detected in negative control')
