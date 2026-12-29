"""Finite identities and rate roundings in ReflectedWindows."""
from fractions import Fraction as Q


def reflect(i,n):
    u = i%(2*n)
    return min(u,2*n-1-u)


def counts(n,m):
    multiplicity = [0]*n
    edges = 0
    groups = 0
    for j in range(n):
        groups+=1
        last = None
        sign = 0
        for i in range(j-m,j+m+1):
            x = reflect(i,n)
            assert 0<=x<n and abs(x-j)<=m
            multiplicity[x]+=1
            if last is not None:
                if not i%n:
                    edges+=1
                    groups+=1
                    sign=0
                    assert last==x
                else:
                    assert abs(last-x)==1
                    assert sign in (0,x-last)
                    sign=x-last
            last=x
    assert multiplicity==[2*m+1]*n
    assert edges==2*m and groups==n+2*m


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for n in range(1,34):
        for m in (*range(0,39),53,67,101):
            counts(n,m)
    assert Q("1.012")*3072/3069<Q("1.013")
    assert Q("1.022")*3000/2997<Q("1.024")
    print("Reflected multiplicities and group counts passed for 1386 windows.")
