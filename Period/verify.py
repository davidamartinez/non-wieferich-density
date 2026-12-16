"""Reproduce the finite checks in the note, using only Python 3."""
from math import gcd, isqrt, lcm

def prime_factors(k):
    s=set()
    a=2
    while a*a<=k:
        if k%a==0:
            s.add(a)
            while k%a==0:k//=a
        a+=1
    if k>1:s.add(k)
    return s

def order(q):
    d=q-1
    for p in prime_factors(d):
        while d%p==0 and pow(2,d//p,q)==1:d//=p
    assert pow(2,d,q)==1
    assert all(pow(2,d//p,q)!=1 for p in prime_factors(d))
    return d

def closure(d):
    while True:
        t=lcm(d,*(order(q) for q in prime_factors(d) if q!=2))
        if t==d:return t
        d=t

def cost(n):return n//gcd(n,pow(2,n,n)-1)

def test():
    assert [order(q) for q in (1093,3511)]==[364,1755]
    assert all(pow(2,p-1,p*p)==1 and pow(2,p-1,p**3)!=1 for p in (1093,3511))
    T=lcm(364,1755)
    assert T==49140 and closure(T)==T and cost(T)==4
    assert all(cost(T*3**k)==4 for k in range(10))
    print("known closure",T,"cost",cost(T),"peak",1093*3511/4,"24 times peak",6*1093*3511)
    for d in range(1,501):
        c=closure(d)
        assert cost(c)==c&-c
        assert all(cost(n)>=cost(c) for n in range(d,10001,d))
    print("closure minimum checked for 500 initial divisors against multiples through 10000")
    total=0
    for q in range(3,50001,2):
        if any(q%a==0 for a in range(3,isqrt(q)+1,2)):continue
        if q<=48:assert pow(2,q-1,q*q)!=1
        else:
            c=closure(lcm(T,order(q)))
            assert 6*(c&-c)<q
            total+=1
    print("gap inequality checked for",total,"odd primes above 48 through 50000")
    # At exponent 6, 3^2 divides M_6 but no excess remains.
    assert 63//(3*7*gcd(6,63))==1
    # 1093 and 3511 do not have relatively prime orders.
    assert gcd(364,1755)==13 and T*13==364*1755
if __name__=="__main__":test()
