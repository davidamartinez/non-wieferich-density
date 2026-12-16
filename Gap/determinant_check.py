"""Finite exact checks for Determinant.md. Uses only Python 3.9+."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, log, prod

def moments(a, k):
    return sum(F(2,abs(2*i-1))**k-F(3,abs(3*i-1))**k
               for i in range(2-a,a+1,2))

def det(M):
    # All pivots below are leading principal minors. Check at each step.
    M=[list(r) for r in M]
    last=1
    for k in range(len(M)-1):
        pivot=M[k][k]
        assert pivot
        for i in range(k+1,len(M)):
            x=M[i][k]
            for j in range(k+1,len(M)):
                M[i][j],r=divmod(pivot*M[i][j]-x*M[k][j],last)
                assert r==0
        last=pivot
    return M[-1][-1]

def primes(N):
    return [p for p in range(2,N+1) if all(p%q for q in range(2,isqrt(p)+1))]

def test(N):
    ix=range(1,N+1)
    d={i:moments(i,1) for i in ix}
    K=[[moments(i,2) if i==j else F(2*i,j*j-i*i)*(d[i]-d[j]) for j in ix] for i in ix]
    for i in ix:
        row=K[i-1]
        assert (-1)**(i+1)*row[i-1]-sum(abs(row[j-1]) for j in ix if j!=i and (i-j)%2==0)>=F(5,32)
    print("n   log|det A|/n²   log|det K|/n²")
    for n in [1,2,4,8,12,16,24,32,N]:
        L=[2*lcm(*range(1,1+max(n+i,3*i if i%2==0 else 0))) for i in range(1,n+1)]
        A=[[K[i][j]*L[i]*L[j] for j in range(n)] for i in range(n)]
        assert all(x.denominator==1 for row in A for x in row)
        D=abs(det([[int(x) for x in row] for row in A]))
        assert D*32**n>=5**n*prod(L)**2
        for p in primes(3*n):
            if p<7: continue
            r=p//4-p//6+(0 if pow(2,p-1,p*p)==1 else 2*(p//6))
            deficiency=max(0,n-r-2*(n-min(n,p//2)))
            assert D%p**deficiency==0
        print(n, round(log(D)/n**2,6), round((log(D)-2*log(prod(L)))/n**2,6))
    print("rank weight and unrestricted small-prime cap, each divided by n²")
    for n in [100,1000,10000,100000]:
        P=primes(3*n)
        W=sum(max(0,n-(p//4-p//6+2*(p//6))-2*max(0,n-p//2))*log(p) for p in P if p>=7)
        print(n,round(W/n**2,6),round(sum(map(log,P))/n,6))

if __name__=="__main__":
    test(48)
