"""Independent backward verification of the short-radix inequalities.

The monotone map used for the scalar upper checks is inverted on one
residue at a time. Strict lag is imposed only on an input, as in the lemma.
No tables or results from verify.py are read.
"""
from sys import argv


def check(b):
    D = b-1
    M,B = b**2,b**3
    k = 5 if b==6 else 6 if b<=16 else 12
    p = 6 if b==6 else k+3
    T = 40 if b==6 else M+2*b
    H = 28*D
    U = B+M+b

    # Floor sums, so no prefix recurrence is needed.
    def digit(x):
        assert x>=0
        ans = x
        while x:
            x //= b
            ans -= D*x
        return ans

    f = [x+digit(x) for x in range(4*B+1)]

    def boundary(limit, residue, maxin):
        # First allowed x with F(x)>limit. An input at or beyond
        # this point would make the entire initial interval unsafe.
        x = max(0,limit-4*D+1)
        x += (residue-x)%D
        while x<=maxin:
            if f[x]>limit:
                return x-1
            x += D
        return maxin

    def rising(entry, start, coef, first, last, lag=False, end=B, top=None):
        if top is None:
            top = 2*B-1
        safe = last
        for i in reversed(range(start,end)):
            allowed = min(i-D,top) if lag else top
            lim = boundary(safe+digit(i)-coef, i+1-coef, allowed)
            safe = top if lim==allowed else lim
            have = first if i==start else entry
            v = min(have,allowed)
            v -= (v-i-1+coef)%D
            assert v<=safe or v<0

    rising(H,0,0,H,B+1,top=U)
    rising(H,0,1,H,H,True,top=U)
    rising(D*p,T,1,D*p,H,top=U)
    rising(H,0,-D,U,H)
    rising(H,0,1-D,U,H)

    def falling(n, floor, start, cap, coef):
        safe = cap
        for j in range(b**n):
            safe = boundary(safe-coef+digit(j), j-1-coef, cap)
            x = start if j==b**n-1 else floor
            x -= (x-j+1+coef)%D
            assert x<=safe

    for n,low,initial,high in [(2,M,M+4*D-3,2*M+2*D),(3,2*M,4*M,2*B)]:
        assert max(f[z]-z for z in range(initial+1))<=D*n
        falling(n,low,initial,initial,0)
        falling(n,low,initial,high,1)

    # Recompute the small carries with a different grouping, using
    # X = r-1 rather than r. Each maximum is found by a local scan.
    hi=(B-1)//D
    while hi>=4:
        lo = hi-hi//11 if hi>=8 else hi
        W = D*hi
        X = 0
        maxX = 0
        for j in reversed(range(W)):
            w = X-(X-j)%D
            v = W-3
            while w>=0 and w+4*D-1>v:
                v=max(v,f[w]-1)
                w-=D
            X = v-digit(j)
            maxX=max(X,maxX)
        assert maxX+1<b**lo
        # If the input to a post-boundary step is i>0, it is enough
        # to upper-bound s(i-1) over this whole range.
        num = max(f[v]-v for v in range(maxX+1))
        assert (X+1)//D <= (D-1)*(lo-(num+D-1)//D), (b,lo,hi)
        hi=lo-1

    # Follow each signed input separately. Memoization shares only
    # already computed suffixes, indexed by BOTH time and state.
    memo={}
    def output(x):
        t=B
        trail=[]
        while t and (t,x) not in memo:
            trail.append((t,x))
            a = x if x>=0 else ~x
            x += (digit(a) if x>=0 else D*k-1-digit(a))-digit(t-1)
            t-=1
        value = memo[(t,x)] if t else x
        for pos in trail:
            memo[pos]=value
        return value
    final = {output(x) for x in range(-2*B,2*M+2*D+1) if (x+1)%D==0}
    assert len(final)==1

    # Invert the terminal LOWER bound. The largest offending predecessor
    # necessarily belongs to a finite interval because F(x)>=x.
    gap = 930 if b==6 else (D*(p-1)+1)*T
    edge = -2*B-1
    need = gap
    for u in range((2 if b==6 else 4)*B):
        lim = need+digit(u)
        x=lim-(D-1)-1
        x -= (x-u)%D
        while x>=0 and f[x%M]-x%M+digit(x//M)+x+D-1>=lim:
            x-=D
        if x<0:
            x=min(-1,lim-D*(p+1)+1+4*D)
            x-=(x-u)%D
            while x>=edge and x+D*(p+1)-2-digit(~x)>=lim:
                x-=D
        need = x+1
        if need<=edge:
            break
    assert need<=edge
    if b==6:
        # Direct pair of low residues rather than the formula for the sum.
        val=sum(D*p-digit(i)-((-1-i)%D) for i in range(T))
        assert val==gap

    print(f"b={b} OK, {len(memo)} states in signed paths, endpoint {final.pop()}",flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for b in (map(int,argv[1:]) if len(argv)>1 else range(6,33)):
        check(b)
