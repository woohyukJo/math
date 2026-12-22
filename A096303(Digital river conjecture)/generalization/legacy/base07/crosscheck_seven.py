"""Independent tests for the base-seven working note."""
from bisect import bisect_right
if not __debug__:
    raise SystemExit("Enable assertions")


def digit(n):
    assert n>=0
    v=n
    while n:
        n//=7
        v-=6*n
    return v


def F(x):
    return x+digit(x)


def safe_reverse():
    inp,out=[],[]
    for x in range(120000):
        if not out or F(x)>out[-1]:
            inp.append(x)
            out.append(F(x))
    for lo,c,n,B,cap in [(49,1,343,236,859),(49,2,2401,859,2808),
                         (98,1,2401,530,1629)]:
        for coeff,limit in [(c-1,B),(c,cap)]:
            safe=limit
            for j in range(n):
                index=bisect_right(out,safe+digit(j)-coeff)
                safe=min(cap,inp[index]-1)
                assert safe>=lo
            assert safe>=B
    print("reverse words OK")


def backward():
    images=[F(x) for x in range(402)]
    for c in range(-max(map(digit,range(169))),2):
        for start,entry,strict in ([(0,168,True),(60,42,False)] if c==1 else [(0,168,False)]):
            bad=set(range(169,402))
            for t in reversed(range(start,2401)):
                u=c-digit(t)
                bad={x for x in range(min(402,t) if strict else 402)
                     if images[x]+u>401 or images[x]+u in bad}
                assert not any(x<=entry for x in bad)
    print("forward preimages OK")


def terminal():
    for r in (0,2,4):
        threshold=2580
        for t in range(1372):
            limit=threshold+digit(t)
            upper=max(0,limit-5)
            x=upper-(upper-t+r)%6
            while x>=-402:
                if (F(x)+5 if x>=0 else x+46-digit(~x)) <limit:
                    break
                x-=6
            if x< -402:
                break
            threshold=x+1
            r=(-r)%6
        assert x< -402
    print("terminal preimages OK")


def carries():
    for n in range(1,5):
        B=7**n
        def s(z):
            assert -B<=z<6*B
            return digit(z) if z>=0 else 6*n-1-digit(~z)

        for e in range(-6*n,0):
            for z in range(6*n+1):
                t,x=e,z
                while True:
                    x+=s(x)+1-s(t)
                    t+=1
                    if x>=t:
                        break
                    assert t<B and x>=-B
                assert t<B

    for j in range(1,6):
        for x in range(j):
            q=j
            while 0<=x<q and q<=9:
                x=F(x)+1-digit(q)
                q+=1
            assert q<=9 and (x>=q or -5<=x<0)

    tab=[0]
    for i in range(1,300000):
        tab.append(max(tab[-1],F(i)))
    n=1023
    groups=0
    while n>=5:
        l=max(5,n-n//17)
        x=0
        for j in reversed(range(6*n)):
            x=max(6*n-3,tab[max(0,x)]-1)-digit(j)
            assert x+1<=36*l
        for j in range(5):
            if x<0:
                break
            x=tab[x]-6*l+digit(j)
        assert x<0
        groups+=1
        n=l-1
    print(groups,"carry ranges checked")


def seed():
    costs=[digit(i) for i in reversed(range(1938,2401))]
    out=set()
    for x in range(-686,1630):
        for v in costs:
            x+=(digit(x) if x>=0 else 35-digit(~x))-v
        out.add(x)
    assert sorted(out)==[-8,6,8]
    print("three final residues OK")


if __name__=="__main__":
    for fn in (safe_reverse,backward,terminal,carries,seed):
        fn()
