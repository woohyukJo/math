"""Finite checks for the A096303 candidate proof. Python >=3.10, no packages.
Run with assertions enabled. Every input is generated here.
"""
from itertools import accumulate
from array import array

if not __debug__:
    raise SystemExit("Assertions must be enabled")
s = int.bit_count

def F(x):
    assert x >= 0
    return x + s(x)

def max_table(N):
    return list(accumulate(map(F, range(N+1)), max))

def reverse(H,N,b):
    # Entry N+1 is absorbing. Rebuild *all* tables out of place at every level.
    # Values below H are replaced by H before lookup.
    L = N.bit_length()
    G = max_table(N)
    m = L + b
    T = [array('I', (min(N+1,max(H,G[max(x,H)]+b-j))
                      for x in range(N+1))) for j in range(m+1)]
    for row in T:
        row.append(N+1)
    for depth in range(100):
        assert all(row[H] <= N for row in T)
        U = [array('I', (left[i] for i in right))
             for left,right in zip(T,T[1:]+T[-1:])]
        if U == T:
            print("reverse",H,N,b,"stable",depth,"endpoint",T[0][H],flush=True)
            return
        T=U
    raise AssertionError("no fixed table")

def forward():
    G = max_table(1<<18)
    for p in range(2,16):
        H=1<<p
        x=mx=H
        for i in range(1<<21):
            x=max(H,G[x]-s(i))
            mx=max(mx,x)
            if x==H and (i&(i+1))==0:
                break
        assert x==H and (i&(i+1))==0 and mx<=H**3
        assert p!=5 or i+1<=512
        print("forward",p,i+1,mx,flush=True)

def carry():
    # Check every k, no interval extrapolation.
    G=max_table(4*4096)
    margin=10000
    for k in range(32,4096):
        R=M=0
        for j in range(k+15,-1,-1):
            R=max(k-2,G[max(0,R-1)])-s(j)
            M=max(M,R)
        d=2*k-R-2*M.bit_length()-4
        assert M<4*k and d>=0
        margin=min(margin,d)
    print("large carry",32,4095,"minimum slack",margin,flush=True)

def short():
    exceptions=set()
    total=peak=0
    for k in range(1,32):
        C=1<<k
        for u in range(1,min(k,C)+1):
            for z in range(min(k+1,C)):
                i=C-u
                v=C+z
                v=F(v)+1-s(i)
                i+=1
                if v>=i:continue
                total+=1
                assert k>=3
                while v<i:
                    assert 0<=v<2*C and 0<=i<2*C
                    peak=max(peak,i-v)
                    assert i-v<=41
                    if (k,i,v)==(6,64,60):
                        exceptions.add((u,z))
                        break
                    assert i<C+5
                    v=F(v)+1-s(i)
                    i+=1
                assert 0<=v<2*C
    assert exceptions
    print("short carry",total,"peak lag",peak,"exception",sorted(exceptions),flush=True)
    R={60}
    for t in range(63,55,-1):
        R={x for x in range(128) if F(x)+1-s(t) in R}
        print("inverse",t,sorted(R),flush=True)
        assert R<=set(range(60,70))
    assert not R

def cap():
    for k in (16,17):
        M=1<<k
        G=max_table(2*M)
        v=M-1
        for j in range(M):
            # P=M, same bound for any allowed prefix.
            upper=max(k-1,1+G[v-M] if v>=M else k-1)
            assert G[v]==M+upper
            v=G[v]-s(j)
            if j!=M-1:
                v=min(v,M+j)
        assert v<=M+3*M//4
        print("capped leaf",k,v-M,flush=True)

def early():
    mx=0
    for i in range(1,7):
        for x in range(i):
            v=x
            t=i
            while 0<=v<t:
                assert t<109
                v=F(v)+1-s(t)
                t+=1
            assert (-6<=v<0) or (v>=t and t<56)
            mx=max(t,mx)
    print("early exit by",mx,flush=True)

def base():
    K=1024
    S=set(range(-4*K,8*K+1))
    for t in range(32*K,22754,-1):
        b=s(t-1)
        S={F(y)-b if y>=0 else K-1-F(-1-y)-b for y in S}
    assert S=={962}
    print("base",K,"t=22754",S,flush=True)

if __name__=="__main__":
    short()
    early()
    cap()
    forward()
    base()
    for args in [(128,512,1),(128,4096,2),(1025,1844,1),
                 (2050,8192,1),(1028,65536,2)]:
        reverse(*args)
    carry()
    print("All finite checks passed.")
