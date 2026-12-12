"""Exact transport of an arbitrary FINITE itinerary. No infinite orbit claimed."""
from fractions import Fraction
from itertools import product
from math import gcd
def Q(u): return 3*u*u+3*u+1
def Y(A,C,u): return 2*A*u+A-C
def rootset(M):return [n for n in range(M) if Q(n)%M==0]
def T(A,C,u):
    M=A*C//2
    assert Q(u)%M==0
    return u+Y(A,C,u)**2*(Q(u)//M)
def inv(A,C,word):
    M=A*C//2
    assert A*C==2*M and 3*C<2*A<4*C and gcd(A,C)==1
    z=0
    for n,r in enumerate(reversed(word)):
        D=(Y(A,C,r)**2*(6*r+3))%M
        assert Q(r)%M==0 and 0<=r<M and gcd(D,M)==1
        x=r;k=1;e=pow(D,-1,M)
        for _ in range(n):
            h=z-T(A,C,x)
            assert h%k==0
            x+=k*M*((h//k*e)%M)
            k*=M
        assert x%M==r and T(A,C,x)%k==z and 0<=x<k*M
        z=x
    return z
def forward(A,C,z,n):
    M=A*C//2
    k=M**n
    w=[]
    for _ in range(n):
        w.append(z%M)
        z=T(A,C,z)% (k//M)
        k//=M
    return tuple(w)
def test(A,C,w,t=0):
    M=A*C//2
    u=inv(A,C,w)+t*M**len(w)
    assert forward(A,C,u,len(w))==tuple(w)
    x=Fraction(A,3*Y(A,C,u))
    assert 0<x<Fraction(2,3)
    b=x.denominator
    last=1
    for r in w:
        assert x==Fraction(A,3*Y(A,C,u)) and x.numerator==A and u%M==r
        q=2*u+1
        for target,expected,can in [(C,3*q,3),(A,2*A*A*(Q(u)//M)-3*q,1)]:
            n=(x.denominator+x.numerator-1)//x.numerator
            n+=int(n%2==0)
            assert n==expected and last<n and Fraction(1,n)<=x<Fraction(1,n-2)
            assert x.numerator*n-x.denominator==target*can
            x-=Fraction(1,n); last=n
            assert x.numerator==target and x.denominator%2==1
        u=T(A,C,u)
        assert x==Fraction(A,3*Y(A,C,u))
    return b,x.denominator.bit_length()
if __name__=='__main__':
    for A,C in [(43,26)]:
        M=A*C//2
        W=rootset(M)
        print('A,C=',A,C,'M=',M,'roots=',W)
        for n in (1,2,3):
            found={test(A,C,w)[0] for w in product(W,repeat=n)}
            assert len(found)==len(W)**n
            print(' rounds',n,'classes',len(found),'minimum initial denominator',min(found))
        for j in (0,1,7):
            print(' 5 rounds exact fraction (initial denominator, final denominator bit count)',test(A,C,(W[0],W[-1],W[1],W[-1],W[0]),j))
        w=tuple(W[(11*i+3*i*i)%len(W)] for i in range(50))
        z=inv(A,C,w)
        assert forward(A,C,z,50)==w
        print(' 50-round finite residue transport successful; no infinite orbit inferred.')
