"""Finite lemmas for the aligned zero class in radices 6 through 32.

All arrays are built locally. Every test uses integer arithmetic.
Run with python verify.py [radix ...] and assertions enabled.
"""
from sys import argv


def verify(b):
    assert 6 <= b <= 32
    D, M, B = b-1, b**2, b**3
    k = 5 if b==6 else 6 if b<=16 else 12
    p = 6 if b==6 else k+3
    floor = 28*D
    T = 40 if b==6 else M+2*b
    gap = 930 if b==6 else (D*(p-1)+1)*T
    assert (b**k-1)//D >= 2**(D+5)+3
    assert (k+2)*D+1<=M and 3*D*k<=3*(b**k-1)
    assert floor < B and k>=5 and p>=6
    assert (2*k+3)*D<=floor and D*p<=floor
    assert 3*(b**k-1)+gap+1<=b**p
    assert 3*(b**k-1)<=b**p-b**5 and gap+floor<=b**5
    length = (2 if b==6 else 4)*B
    assert 3*(b**k-1)+length*(D*p+1)<b**p-gap
    assert 2*M+2*D<=B

    # Digit sums and maxima on one residue class. F need not be monotone.
    L = 4*B
    s = bytearray(L+1)
    for i in range(1,len(s)):
        s[i] = s[i//b]+i%b
    G = [0]*(4*B+1)
    for i in range(len(G)):
        G[i] = max(i+s[i],G[i-D] if i>=D else 0)

    def forward(entry,c,start,initial,lag=False):
        # Forward increments F(x)+c-s(i) preserve x=i+1-c mod D.
        U = peak = initial
        for i in range(start,B):
            x = U - (U-i-1+c)%D
            if lag:
                x = min(x,i-D)
            U = entry if x<0 else max(entry,G[x]+c-s[i])
            peak = max(peak,U)
            assert U<2*B
        return U,peak

    U = B+M+b
    end1,peak1 = forward(floor,0,0,floor)
    end2,peak2 = forward(floor,1,0,floor,True)
    end3,peak3 = forward(D*p,1,T,D*p)
    assert end1<=B+1 and max(end2,end3)<=floor
    assert max(peak1,peak2,peak3)<=U
    for c in (-D,1-D):
        end,peak = forward(floor,c,0,U)
        assert end<=floor and peak<2*B

    def reverse(H,bound,ceil,n):
        # Coefficients <0 reduce to 0 by translating the decreasing
        # clock. Their first steps have net cost at least D*n+1.
        assert H<=bound and max(s[:bound+1])<=D*n
        for c in (0,1):
            level = bound
            for i in reversed(range(b**n)):
                x = level-(level-i+c+1)%D
                assert 0<=x<len(G)
                level = max(H,G[x]+c-s[i])
                assert level<=(bound if c==0 else ceil)
        return level

    seed_hi = 2*M+2*D
    level = reverse(M,M+4*D-3,seed_hi,2)
    large_hi = reverse(2*M,4*M,2*B,3)

    # Carry estimates for k>=4 with D*k<b^3. R bounds C-v while
    # below the diagonal. The final displacement is a multiple of D.
    def carry(lo,hi):
        H = D*hi
        R = peak = 0
        for u in range(H,0,-1):
            a = R-1-(R-u)%D
            R = max(0, H-2-s[u-1], (G[a] if a>=0 else 0)-s[u-1])
            peak = max(peak,R)
        assert peak < b**lo
        maxsum = max(s[:max(1,peak)])
        # A quotient (s(r-1)+j+1)/D is integral and j<=D-2.
        dec = lo - (maxsum+D-1)//D
        return dec>0 and R//D <= (D-1)*dec

    lo,groups = 4,0
    last = (B-1)//D
    while lo<=last:
        hi = min(last,lo+lo//4)
        if not carry(lo,hi):
            hi = lo
            assert carry(lo,lo),(b,lo)
        lo=hi+1
        groups+=1

    # K=D*k-1 seed. All aligned incoming z from the preceding signed word.
    K = D*k-1
    states = set(range(-2*B+(-1+2*B)%D,seed_hi+1,D))
    size = len(states)
    for t in range(B,0,-1):
        states = {y+(s[y] if y>=0 else K-s[-1-y])-s[t-1] for y in states}
        if len(states)==1:
            break
    assert len(states)==1
    value, = states
    stop = t-1

    # Gap before each new clock power. During the final two or four blocks
    # of length B, use the smallest allowed exponent j=p.
    def digit(y):
        assert 0<=y<min(b**6,len(s)*M)
        return s[y//M]+s[y%M]
    def uncharged(y):
        return y+D*(p+1)-2-digit(-1-y) if y<0 else y+D-1+digit(y)

    # Store all lower minima on the negative part plus the smallest
    # nonnegative input in the same residue class.
    edge = -2*B-1
    near = [0]*(D-edge)
    for y in range(D-1,edge-1,-1):
        near[y-edge] = uncharged(y) if y>=0 else min(uncharged(y),near[y+D-edge])
    low = edge
    for u in reversed(range(length)):
        x = low+(u-low)%D
        if x<0:
            best = near[x-edge]
        else:
            best = uncharged(x)
            z = x+D
            while z+D-1 < best:
                best = min(best,uncharged(z))
                z += D
        low = best-s[u]
        assert low>=edge
    assert low>=gap
    if b==6:
        # Each term is a pointwise upper bound on the increment below P.
        moves = [D*p-(D-1)-D*(s[i]//D) for i in range(T)]
        assert min(moves)>=0 and sum(moves)==gap

    print(b,k,p,max(peak1,peak2,peak3),level,large_hi,
          groups,size,stop,value,low,gap,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print("b k p peak Z1 Z2 groups count time value lower gap")
    for radix in (map(int,argv[1:]) if len(argv)>1 else range(6,33)):
        verify(radix)
