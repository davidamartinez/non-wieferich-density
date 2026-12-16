from fractions import Fraction
from math import isqrt
def scan(p):
    def residue(q):
       assert q.denominator%p
       return q.numerator*pow(q.denominator,-1,p)%p
    def step(i,k):
       return Fraction(2,abs(2*i-1))**k-Fraction(3,abs(3*i-1))**k
    odds=[0,0]
    evens=[0,0]
    print(p, (pow(2,p-1,p*p)-1)//p)
    for a in range(1,(p+1)//2):
        terms=odds if a%2 else evens
        c=p if a%2==0 and 3*a>p else 1
        for k in (1,2):
            terms[k-1]+=step(a,k)+(step(2-a,k) if a>1 else 0)
        print(c, residue(c*terms[0]), residue(c*c*terms[1]))
for p in list(range(7,512))+[1021,1091,1093,1097,3511]:
    if all(p%d for d in range(2,isqrt(p)+1)): scan(p)
