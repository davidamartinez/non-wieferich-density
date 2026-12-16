"""Small exact CRT tests for the final section of Determinant.md."""
from math import gcd

def check(n,primes):
    m=2**n-1
    g=gcd(m,n)
    c=n//g
    N=m//g
    F=1
    left=N
    for p in (1093,3511):
        if left%p==0:
            assert left%(p*p)==0 and left%(p**3)!=0
            F*=p*p
    U=N//F
    S=0
    for p in primes:
        assert left%p==0
        while left%p==0:left//=p
        Q=(pow(2,p-1,p*p)-1)//p
        assert gcd(c,p)==1 and (N//p+c*Q)%p==0
        if Q:
            b=(-F*pow(c*Q,-1,p))%p
            assert b*(U//p)%p==1
            S+=b*(U//p)
    assert left==1 and S%U==1%U

def factors(x):
    p=3
    while p*p<=x:
        if x%p==0:
            yield p
            while x%p==0:x//=p
        p+=2
    if x>1:yield x

for n in range(1,51):check(n,list(factors(2**n-1)))
print("Complete factorizations and CRT identity passed at exponents 1 to 50")
for p,d in [(1093,364),(3511,1755)]:
    for n in (d,d*p):
        m=2**n-1
        g=gcd(m,n)
        assert (m//g)%(p*p)==0 and (m//g)%(p**3)!=0
print("Known square contributions persist at the order and at p times the order")
