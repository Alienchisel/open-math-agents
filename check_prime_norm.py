"""Independent integer checks for the fixed cubic field. No third-party packages."""
import csv
from collections import Counter
from itertools import permutations
from math import gcd, prod
from pathlib import Path

def g(x):
    return x*(x*x+8)-210

# Sieve by multiples, separate from the trial's divisor test.
primes=set(range(2,310))
for p in range(2,310):
    if p in primes:
        primes.difference_update(range(2*p,310,p))
primes=sorted(primes)
by_p={p:[r for r in range(p) if g(r)%p==0] for p in primes if p>=5}
expected=[(p,r) for p,rs in by_p.items() for r in rs]
print("Rational primes in [5,309]:",len(by_p))
print("Root count -> number of primes:",sorted(Counter(map(len,by_p.values())).items()))
print("Roots to check:",len(expected))

def mul_tau(v):
    a,b,c=v
    return (210*c,a-8*c,b)

def det(v):
    columns=[v,mul_tau(v),mul_tau(mul_tau(v))]
    total=0
    for s in permutations(range(3)):
        inv=sum(s[i]>s[j] for i in range(3) for j in range(i+1,3))
        total+=(-1)**inv*prod(columns[i][s[i]] for i in range(3))
    return total

def product(u,v):
    columns=[u,mul_tau(u),mul_tau(mul_tau(u))]
    return tuple(sum(v[j]*columns[j][i] for j in range(3)) for i in range(3))

# Independently certify the position in (p,tau-r)^3 by an integer identity.
# Put x=tau-t, d=g'(t), B=tau+2t. Then
# d^2 x = B^2 x^3 - (d - B x) g(t).
# If u d^2 + v p^3 = 1, this writes x in the ideal (p^3,x^3).
def direct(p,r,t,f):
    n=p**3
    x=(-t,1,0)
    B=(2*t,1,0)
    d=3*t*t+8
    assert (t-r)%p==0 and g(t)%n==0 and gcd(n,d)==1
    u=pow(d*d,-1,n)
    v=(1-u*d*d)//n
    z=product(B,x)
    term=(d-z[0],-z[1],-z[2])
    X=tuple(v*x[i]-u*(g(t)//n)*term[i] for i in range(3))
    Y=tuple(u*a for a in product(B,B))
    x3=product(x,product(x,x))
    assert tuple(n*i+j for i,j in zip(X,product(Y,x3)))==x
    a,b,c=f
    value=a+b*t+c*t*t
    assert value%n==0
    L=(b+c*t,c,0)
    A=product(L,X)
    C=product(L,Y)
    A=(A[0]+value//n,A[1],A[2])
    assert tuple(n*i+j for i,j in zip(A,product(C,x3)))==f
    assert det(f)==n

seen=[]
with Path(__file__).with_name("candidates.csv").open(newline="",encoding="utf-8") as fp:
    for row in csv.DictReader(fp):
        p,r,t,a,b,c=(int(row[k]) for k in ("p","r","lift","a","b","c"))
        assert 0<=t<p**3
        direct(p,r,t,(a,b,c))
        seen.append((p,r))
assert sorted(seen)==expected
print("Direct expansions in (p^3,(tau-t)^3) and determinant checks:",len(seen))
print("Every required root is covered exactly once.")

# A comparative trial using only tau-k and the completely split rational primes.
# Keep relations with no prime factors outside the cutoff. Treat the ideals
# over 2 and 3 as known. Accept a new residue only with multiplicity one.
def propagation(bound):
    relations=[]
    for k in range(-bound,bound+1):
        n=abs(g(k))
        terms=Counter()
        for p in primes:
            if n==1: break
            while n%p==0:
                n//=p
                if p>3:
                    terms[(p,k%p)]+=1
        if n==1 and terms:
            relations.append(terms)
    for p,rs in by_p.items():
        if len(rs)==3: relations.append(Counter((p,r) for r in rs))
    known=set()
    while True:
        before=len(known)
        for eq in relations:
            rest=set(eq)-known
            if len(rest)==1 and eq[next(iter(rest))]==1:
                known.update(rest)
        if len(known)==before: break
    assert known<=set(expected)
    print("Relations |k| <=",bound,"rows",len(relations),"reached",len(known),"remaining",len(expected)-len(known))
for bound in (50,309,2000):
    propagation(bound)
