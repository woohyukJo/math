"""Alternative checks for BaseFour.tex, independent of verify.py. Python 3.10+."""
from bisect import bisect_right

if not __debug__:
    raise SystemExit("Enable assertions")


def digits(x):
    # x - 3*(floor(x/4)+floor(x/16)+...) = digit sum
    assert x>=0
    z = x
    while x:
        x //= 4
        z -= 3*x
    return z


def F(x):
    return x+digits(x)


def records(M):
    heights,inputs = [],[]
    for x in range(M+1):
        y = F(x)
        if not heights or y>heights[-1]:
            heights.append(y)
            inputs.append(x)
    return heights,inputs


def decreasing():
    # Backward safe prefixes. The next strict record gives the first
    # input whose image would exceed an output bound.
    seen,at = records(101478)
    for c,length,B,peak in ((0,512,1052,1121), (1,512,1121,1538),
                            (2,32768,4648,6199), (3,131072,22796,101478)):
        for shift,limit in ((c,peak),(c-1,B)):
            safe = limit
            for j in range(length):
                index = bisect_right(seen,safe+digits(2*j)-shift)
                cut = at[index] if index<len(at) else peak+1
                safe = min(peak,cut-1)
                assert safe>=768
            assert safe>=B
    print("reverse safe prefixes OK")


def ascending():
    # Trace inputs that could ever escape the peak or end too high.
    for entry,length,limit,bound,c0,c1 in (
            (40,128,69,40,0,0), (96,2048,324,96,0,1),
            (24,128,69,40,64,1)):
        images = [F(x) for x in range(limit+1)]
        for coef in range(1 if c0 else -max(map(digits,range(entry+1))),c1+1):
            bad = set(range(bound+1,limit+1))
            for clock in reversed(range(c0,length)):
                shift = coef-digits(2*clock)
                bad = {x for x,y in enumerate(images) if y+shift>limit or y+shift in bad}
                if coef==1 and not c0:
                    assert not any(x<=entry and ((x-2*clock-1)*(-1)**clock+1)%3==0
                                   for x in bad)
                else:
                    assert not any(x<=entry for x in bad)
    print("forward backward-reachability OK")


def lagging():
    # Work backwards directly from the forbidden final values (>16).
    values = [F(x) for x in range(4096)]
    bad = None
    for t in range(4095,0,-2):
        shift = 2-digits(t)
        if bad is None:
            bad = {x for x in range(t) if values[x]+shift>16}
        else:
            bad = {x for x in range(t) if values[x]+shift in bad}
        assert not bad.intersection(range(22))
    print("backward strict-lag test OK")


def local():
    # Express the dynamics in offsets from the boundary itself.
    total = 0
    for k in range(1,8):
        P = 4**k
        def digit_offset(a):
            assert -P<=a<3*P
            return 3*k-1-digits(-a-1) if a<0 else digits(a)
        for q in range(1,3*k+1,2):
            for a in range(3*k+1):
                if (a+q)*(-1)**((q+1)//2)%3 != 1:
                    continue
                t,x = -q,a
                while True:
                    x += 2+digit_offset(x)-digit_offset(t)
                    t += 2
                    if x>=t:
                        break
                    if t==2-q:
                        total += min(3,3-a//P)
                    assert -P<=x<P and t<P
                assert t<P
    assert total==162
    for s,x,c,u in ((3,2,19,21),(5,0,9,-2),(5,3,19,21),
                    (7,0,9,-2),(7,3,21,-2),(7,6,19,21)):
        for t in range(s,c,2):
            assert 0<=x<t
            x = F(x)+2-digits(t)
        assert x==u
    print("offsets and local repairs OK")


def grouped():
    # Use X=r-1, a different grouping from the main checker, and
    # query maxima through the last index of a record.
    values,pos = records(120000)
    def G(x):
        return values[bisect_right(pos,x)-1]
    costs = [digits(2*j) for j in range(24576)]
    b = 16383
    count = 0
    while b>=8:
        a = max(8,b-b//13)
        X = 0
        for cost in reversed(costs[:(3*b+1)//2]):
            X = max(3*b-4,G(max(0,X))-2)-cost
            assert X+1<=6*a
        X = G(X)-3*a
        assert X<0 or G(X)-3*a+3<=0
        b = a-1
        count += 1
    print(count,"alternative carry ranges OK")


def initial():
    seen = 0
    costs = [digits(t) for t in range(32766,20707,-2)]
    assert len(costs)==16384-10354
    for x in range(-374,1122):
        if (x-32767)%3 != 2:
            continue
        seen += 1
        for cost in costs:
            x += (digits(x) if x>=0 else 749-digits(~x))-cost
        assert x==735
    assert seen==498
    print("all 498 starts reach 735")


def example():
    for r in (1,2):
        for x in range(r,18,3):
            n = 0
            while x<262151:
                x = F(x)+498
                n += 1
            assert x==262151 and n==514-r
    print("timing example OK")


if __name__=="__main__":
    for test in (decreasing,ascending,lagging,local,grouped,initial,example):
        test()
    print("Independent checks passed.")
