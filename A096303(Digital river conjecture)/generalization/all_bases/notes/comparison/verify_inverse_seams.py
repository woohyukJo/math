"""Integer enclosures for InverseSeams, using the DigitProfile grid."""
from fractions import Fraction as Q
from functools import cache

from verify_digit_profile import interval_grid
from verify_eight_rotations import S, minorant


def excludes(w,s,n):
    return 2**(n-1)*(s+w/(1+w))-w/(1+w) < Q(6,13)+min((s-w)/2,(s-w)/4)


@cache
def widths(B,seed,order=5):
    """Return upper widths (starting at order one) for d_1 <= seed."""
    assert S % B==0 and 1<=order<=6 and 0<seed<=Q(1,4)
    grid = [0]+interval_grid(S,16,8)
    size = len(grid)
    assert size==130 and grid[-1]==S
    error = 150*S//B
    w = -(-seed*S//1)
    result = [w]
    # The geometric velocity bound 1+x gives slope 1/(2+x).
    basic_n = [S]*size
    basic_d = [2*S+x for x in grid]
    numer,denom = basic_n.copy(),basic_d.copy()
    for i,x in enumerate(grid[1:],1):
        for m in range(1,12):
            if not excludes(seed,Q(x,S),m):
                break
            numer[i],denom[i] = m,m+1
    for level in range(1,order):
        assert all(numer[i]*denom[i+1] >= numer[i+1]*denom[i]
                   for i in range(1,size-1))
        low = minorant(grid,numer,denom)
        new_w = w-low(w)+error+S//B
        if level==1:
            # A velocity cap through the actual width, from (5).
            new_w = min(new_w,(w+2)//3+error+S//B)
        assert 0 < new_w < w
        result.append(new_w)
        # Use the old table for every integral on this pass.
        u,count = S,0
        ns,ds = basic_n.copy(),basic_d.copy()
        for i in range(size-1,0,-1):
            while low(u)-error > w+grid[i] and count < 10000:
                u = low(u)-error
                count += 1
            if count:
                ns[i],ds[i] = count,count+1
        numer,denom = ns,ds
        w = new_w
    return tuple(Q(x,S) for x in result)


def check_polynomial():
    a,b,c = Q(4,7),Q(3,7),Q(2,5)
    assert 2*c-3*c**2-2*a+2*a**2<0 and a>b>c
    # The identity has degree at most four.
    for i in range(5):
        r = Q(i,4)
        p = H = Q(1,6)
        d = (4+2*r-3*r*r)/24
        t = (2*a-2*a*a)*(Q(1,2)-p)+(b-b*b)+(2*c-3*c*c)*p
        t += (a*a-c*c)*(1-r)*d+(c*c-b*b)*H
        z = r-Q(1,2)
        assert 117600*((2-r)*(t-2*d)-d)==13-106*z+52264*z**2-25320*z**3-2448*z**4
    assert 52264-25320//2-2448//4==38992
    assert 106**2 < 4*13*38992


def short_table():
    b = 2**16
    d = Q(13,72)
    assert 2*Q(1,8)+d < Q(6,13)+(Q(1,8)-d)/2
    assert Q(11,20) < Q(6,13)+(Q(11,20)-d)/4
    assert Q(2,1)+Q(1,6)+Q(8,13)<3

    def times(x,y):
        t = Q(1)
        for _ in range(3):
            t = min(2*t/3, x/6+t/2, (x+y)/6+t/3)-Q(24,b)
            yield t

    e = Q(25,b)
    assert d<Q(".181") and d/3+e<Q(".061")
    assert Q(".061")/3+e<Q(".021")
    t1,t2,_=times(Q(".125"),Q(".55"))
    assert t1>Q(".181")+Q(".26") and t2>Q(".181")+Q(".061")
    assert list(times(Q(".061"),Q(".26")))[-1] > Q(".061")+Q(".021")
    assert Q(2,3)+Q(2,9)+Q(1,12)==Q(35,36)
    print("Three-cell certificate passed.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_polynomial()
    short_table()
    assert widths(2**23,Q(".181"))[-1]<Q(".000512")
    assert excludes(Q(13,72),Q(1,8),2)
    assert excludes(Q(13,72),Q(11,20),1)
    for s in (181,140,110,90,70,50,40,30):
        seq = widths(2**23,Q(s,1000))
        print(s,*[-(-w*10**6//1) for w in seq[1:]])
