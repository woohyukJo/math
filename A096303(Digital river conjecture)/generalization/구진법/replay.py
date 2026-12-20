"""Independent replay for the other base-nine finite inputs, Python 3.10+."""
if not __debug__:
    raise SystemExit("Enable assertions")


def digit(n):
    assert n>=0
    a=0
    while n:
        n,d=divmod(n,9)
        a+=d
    return a


def short():
    losses=0
    for k in range(1,5):
        L=9**k
        for d in range(1,9):
            C=d*L
            for i in range(C-8*k,C):
                for y in range(C,C+8*k+1):
                    if not (C<=y<9*L and (y-i)%8==0):
                        continue
                    x=y
                    for t in range(i,C+L-1):
                        x+=digit(x)+1-digit(t)
                        # An ordinary checkpoint step may leave the prefix above.
                        if t>i or x<t+1:
                            assert 0<=x<9*L
                        if x>=t+1:
                            break
                        if t==i:
                            losses+=1
                    else:
                        raise AssertionError((i,y))
    assert losses==240
    print("short losses",losses)


def early():
    # A verified tail stops at an upper or lower exit.
    checked=set()
    latest=0
    for t0 in range(1,1001):
        for y0 in range(t0%8,t0,8):
            t,y=t0,y0
            path=[]
            while 0<=y<t and (t,y) not in checked:
                assert t<5000
                path.append((t,y))
                y+=digit(y)+1-digit(t)
                t+=1
            assert -40<=y<=5100
            latest=max(latest,t)
            checked.update(path)
    print("early exit or cached tail by",latest)


def cap():
    # Record the last possible launch below the prefix by adding all such
    # outputs. Trace only nonnegative values that remain strictly behind.
    M=9**6
    ds=bytearray(M)
    for i in range(M):
        ds[i]=ds[i//9]+i%9
    S=set()
    for i in range(M):
        S=set(range(min(i+1,48-ds[i]))) | {
            x+ds[x]+1-ds[i] for x in S if 0<=x+ds[x]+1-ds[i]<=i}
    assert not S
    print("cap final set empty")


def base():
    K=79999
    S=set(range(-(K//2),120119))
    ops=0
    for j in reversed(range(4523903,4782969)):
        ops+=len(S)
        cost=digit(j)
        S={x+(digit(x) if x>=0 else K-digit(-1-x))-cost for x in S}
    assert S=={30365} and ops==4509030
    print("base",sorted(S),ops)


if __name__=="__main__":
    short()
    early()
    cap()
    base()
