"""Rational checks for short periods. Standard Python, assertions required."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from math import log, lcm
from functools import cache
from bisect import bisect_left, bisect_right

S = 10**10


def ceil(a):
    return -(-a//1)


def up(a):
    return ceil(a*S)


def down(a):
    return a*S//1


def low_exp(x):
    a = Q(1)
    for i in range(27, 0, -1):
        a = 1+x*a/i
    return a


def log_hi(x):
    assert x >= 1
    n = 0
    while x >= 2:
        n += 1
        x /= 2
    u = (x-1)/(x+1)
    v = u*u
    # remainder factor with 1/(1-v)
    s = Q(1, 23)/(1-v)
    for i in range(21, 0, -2):
        s = Q(1, i)+v*s
    return n*Q(".693147181")+2*u*s


def cycles(maximum=10):
    for l in range(2, maximum+1):
        m = 2**l-1
        for z in range(1, m):
            nums = [z*2**i % m for i in range(l)]
            if len(set(nums)) == l and z == min(nums):
                yield tuple(Q(x, m) for x in sorted(nums))


def first(A):
    l = len(A)
    lam = min(sum((x-t)%1 for t in A)/l for x in A)
    p = sum(A)/l
    knots = [0, *sorted(1-x for x in A), 1]
    phi = [1/(1-p+Q(i,l)) for i in range(l+1)]
    j = sum(phi[i]*(y-x) for i, (x, y) in enumerate(zip(knots,knots[1:])))
    for i, (x, y) in enumerate(zip(knots,knots[1:])):
        dt = phi[i]**2/(1+phi[i])
        if j-dt*(y-x) <= 1:
            a = x+(j-1)/dt
            break
        j -= dt*(y-x)
    d = sum((phi[i]-1)*max(0, min(y,Q(1,2))-max(x,a))
            for i,(x,y) in enumerate(zip(knots,knots[1:])))
    q = a+1-d
    assert Q(".019") < a <= Q(1,6) and Q(".05") < d <= Q(1,6)
    assert lam > Q(".099") and Q(".95") < q <= 1
    return lam, a, d, q


def fast(A):
    l = len(A)
    targets = [(x+j, sum(A)/l+Q(h,l)+j) for h,x in enumerate(A,1)
               for j in (-1,0,1,2) if sum(A)+h+l*j > 0]
    # Propose c and mu using floats, then test the lower bound by rationals.
    m, c = max((min(float(y)-100*log(r)/k for y,r in targets), k)
               for k in range(75,161))
    m, c = Q(int(m*10000)-1,10000), Q(c,100)
    assert Q(3,4) <= c <= Q(8,5) and 0 < m <= Q(1,2)

    assert m > Q(".13")
    assert all(low_exp(c*(y-m)) > r for y,r in targets)
    return m, c


class Flow:
    def __init__(self, A):
        self.l = len(A)
        self.p = sum(A)
        assert self.p.denominator == 1 and 1 <= self.p < self.l
        knots = [1-x for x in reversed(A)]
        self.p0 = knots[self.p.numerator-1]
        self.q0 = knots[self.p.numerator]
        self.knots = [x+k for k in range(-4,4) for x in knots]
        self.v = {i:1+(i-4*self.l-self.p)/self.l for i in range(len(self.knots)+1)}

    def period(self, a, y, clip=False):
        # z = a + t - y + m in a spatial strip [m,m+1].
        t, steps = Q(0), 0
        while t < 1:
            steps += 1
            assert steps < 100
            m = y//1
            if y == m:
                if a+t < self.p0:
                    pass
                elif a+t >= 1+self.q0:
                    m -= 1
                else:
                    t = 1+self.q0-a
                    continue
            z = a+t-y+m
            assert self.knots[0] < z < self.knots[-1]
            j = bisect_right(self.knots,z)
            h, v = 1-t, self.v[j]
            if v > 0:
                h = min(h,(self.knots[j]-z)/v)
            elif v < 0:
                if clip:
                    v = Q(0)
                else:
                    j = bisect_left(self.knots,z)
                    v = self.v[j]
                    assert v < 0
                    h = min(h,(self.knots[j-1]-z)/v)
            if v > 1:
                h = min(h,(y-m)/(v-1))
            elif v < 1:
                h = min(h,(m+1-y)/(1-v))
            assert h > 0
            t += h
            y += (1-v)*h
        return y

    def cap(self,a,sign,n):
        y = Q(0)
        best = 10
        for i in range(1,n+1):
            y = self.period(a,y)
            best = min(best,Q(ceil(sign*y),i))
            if y.denominator == 1:
                break
        return max(Q(0),best)

    def minimum(self,a,sign,n):
        y = Q(0)
        best = Q(0)
        for i in range(1,n+1):
            y = self.period(a,y)
            best = max(best,Q((sign*y)//1,i))
            if y.denominator == 1:
                break
        return best

    def launch(self,a):
        y = Q(0)
        for i in range(1,101):
            y = self.period(a,y,True)
            assert y >= 0
            if y >= 1:
                return max(i,2)
        raise AssertionError("no launch")


def rates(A, flow):
    l = len(A)
    n = 512 if l == 2 else 256 if l == 3 else 96
    h = 60 if l <= 3 else 28
    lam, p, d, q = first(A)
    step = d/n
    def partition(point,sign):
        # A cap at the larger radius covers all intervening radii by order.
        z = [Q(0)]*(n+1)
        z[n] = flow.cap(point-sign*d,sign,h)
        def split(lo,hi):
            if hi == lo+1:
                return
            if z[lo] == z[hi]:
                z[lo+1:hi] = [z[hi]]*(hi-lo-1)
                return
            mid = (lo+hi)//2
            z[mid] = flow.cap(point-sign*step*mid,sign,h)
            split(lo,mid)
            split(mid,hi)
        split(0,n)
        return z
    ua,da = partition(p,1),partition(q,-1)
    assert max(ua) <= Q(".75") and max(da) <= Q(".75")
    return ua, da


def curve(B, step, v, sign):
    # Values are upper rounded in units 1/S. Changes are priced once per part.
    assert all(x <= y for x,y in zip(v,v[1:]))
    base = Q("1.52")/B
    score, candidates = [up(base)],[0]
    for i in range(1,len(v)):
        cap = v[i]
        k = up(step*cap/(1-sign*cap))
        h = up(base/(1-sign*cap))
        score.append(h+min(score[j]+k*(i-j) for j in candidates))
        if i+1<len(v) and cap < v[i+1]:
            candidates.append(i)
    return score


def parameters(B):
    if B >= 2**25:
        return 200000,1500,Q(".922")
    if B >= 2**24:
        return 100000,833,Q(".919")
    if B >= 2**22:
        return 30000,301,Q(".90")
    if B >= 2**17:
        return 1000,22,Q(".82")
    return 0,0,Q(".66")


@cache
def required(C,u10):
    u = Q(u10,10)
    return up(log_hi(1+C/u)/u)


def launches(flow, p, q):
    v = flow.minimum(p+Q(".025")-1,1,48)
    falling = flow.minimum(q+Q(".006"),-1,40)
    caps = {}
    for k in (1,2,4,7,10,15,20,30,40,50,60,80,100,120,160,200,
              250,300,350,400,500,600,800,1000):
        s = Q(k,10000)
        n = flow.launch(p-s)+1
        if n not in caps:
            caps[n] = s
    assert v >= 1 and 0 < falling <= 3 and flow.launch(p-Q(".02")) <= 10
    return v, falling, [(n,int(s*10000)) for n,s in caps.items()]


def costbands():
    n = 2048
    while n < 8192:
        C = min(n+128 if n < 4096 else n+1024,8192)
        yield n,C
        n = C
    for i in range(13,26):
        yield 2**i,2**(i+1)


def cost_row(A, flow, F, slope, ua, da, ldata, B, C):
    l = len(A)
    lowcost = A[0].denominator
    if lowcost > 1:
        B = max(B, 1+lowcost*ceil(Q(2048-1,lowcost)))
    if B >= C:
        return None
    lam, p, d, q = first(A)
    V, falling, launch = ldata
    N = len(ua)-1
    step = d/N
    asc = curve(B,step,ua,1)
    des = curve(B,step,da,-1)
    # Costs in units of 1/b.
    Linf = min(sum((v-z)%1 for v in A)/l for z in A)
    assert Linf >= p
    gain = Q(".2") if Linf-p >= Q(".2") else Q(0)
    eu = Q("7.2")+Q(l,4)+Q("1.01")*(l+1)
    eu -= gain*(2+Q(l+1,2))
    ed = Q("3.2")+Q(l,4)+Q("1.50")*(l+1)
    ed -= gain*(1+Q(l+1,2))
    ea = Q("2.2")+Q(l,4)+Q("1.0")*(l+1)
    ea -= gain*(1+Q(l+1,2))
    assert p+(eu+1)/B < Q(".18")
    assert q-1-(ed+2)/B > Q("-.065")
    assert max(x for x in A if 2*x < 1)+p+(eu+5)/B < Q(".60")
    if F <= Q(".19") and slope <= Q(".8"):
        g0 = F-(Q("1.4")*l+Q("5.5"))/(B-1)-Q("8.2" if l == 10 else "7.1")/B
    else:
        g0 = F-Q(4*l+5,B-1)-Q(15,B)
    # Express each remaining inequality as an integer comparison with common
    # denominator Z. Including V's numerator also makes the division by V exact.
    Z = lcm(S, step.denominator, p.denominator, g0.denominator, B*10000)*V.numerator
    def fixed(x):
        y = x*Z
        assert y.denominator == 1
        return y.numerator

    step0 = fixed(step)
    p0, d0 = fixed(p), fixed(d)
    start = fixed(-(eu+1)/B)
    stop = fixed(d+(ed+2)/B)
    shift_up = fixed((eu+Q(".1"))/B)
    shift_down = fixed((ed+Q("1.1"))/B)
    exclusion = fixed(Q(".0061")+Q(29,B))
    zero_w = fixed(Q(".005"))
    gbase = fixed(g0-(Q("1.2")+l)/B)
    gmin = Z//B
    launch0 = [(n, fixed(Q(s,10000))) for n,s in launch]
    price = fixed(ea+Q(".1"))
    Q0,j0,cap = parameters(B)
    limit = fixed(10*cap)
    opt, skipped = [],0
    for j in range(start//step0,N+1):
        low = max(start, j*step0)
        high = stop if j == N else (j+1)*step0
        ai = p0-high
        i = max(0,-(-(high+shift_up)//step0))
        k = max(0,-(-(d0-low+shift_down)//step0))
        w = min(asc[i] if i<=N else S, des[k] if k<=N else S)*(Z//S)
        assert 20*w < Z
        if (d0-high-exclusion-w)*falling.numerator > (w+2*gmin)*falling.denominator:
            skipped += 1
            continue
        # Minimize the sum of periods and the integer angular correction.
        def proposal(n,s):
            a0 = price+(s-low)*((B if s<low else C)-1)
            toll = max(1, -(-a0//Z))
            return n+toll,n,toll,s

        spend,n,cost,s = min(proposal(n,s) for n,s in launch0)
        assert cost>=1 and cost*Z>=price+(s-low)*(B-1)
        assert cost*Z>=price+(s-low)*(C-1)
        K = max(8*gmin, w+2*gmin)
        q,r = divmod((K+101*(gmin//100))*V.denominator, V.numerator)
        assert r == 0
        h = max(8*gmin, q+gmin)
        extra = int(ai<zero_w)
        J = max(w+(3+extra)*gmin, h+spend*gmin)
        assert 100*(J+l*gmin) < 9*Z
        G = gbase+ai-J
        U = J+(2*l+2)*gmin
        if Q0:
            U += 2*gmin
            u10 = min(1500, (limit-1)//U, 10*B//Q0)
            assert 200 <= u10 and Q0*u10<=10*B and u10*U<limit
        else:
            u10 = max(min(1000,(676*(Z//100)-1)//U,B//6),
                      min(1000,3*B//10,(660*(Z//100)-1)//U))
            assert u10>=90
            assert ((100*u10*U < 660*Z and 10*u10 <= 3*B) or
                    (100*u10*U < 676*Z and 6*u10 <= B))
        req = required(C,u10)
        opt.append((G*S//Z-req, str(A[0]), j,n,cost,u10))
    return min(opt),len(opt),skipped


def signed_identities():
    """Small exact illustrations of the lattice formula and its translations."""
    for b in (7, 19, 32, 61):
        D, M, B = b-1, b*b, b**3
        def s(x):
            t = 0
            while x:
                x, digit = divmod(x,b)
                t += digit
            return t
        for d in (-D, -1, 2, D, b+5):
            for representative in (1, D//2, D-1):
                for i in (0, b-1, b, M-2, M-1):
                    for a in (-M-1,-M,-1,0,1,M-1,M, B-1):
                        x = a-(a-i-d-representative)%D
                        X,t = Q(x,M),Q(i,b)
                        u = Q(d,D)+(t-X)/D
                        f = Q(representative,D)
                        arg = u+t%1-X
                        height = f-(arg+f)//1-X//1
                        y = x+s(x%B)+x//B+1-d-s(i)
                        assert y == x+1+D*(height-X//b)
                        for q in (0,1,2):
                            for k in (0,2):
                                j = i+q*b+k
                                v = Q(d,D)+(Q(j,b)-X-1)/D
                                newarg = v+Q(j,b)%1-X-1+(X+1)//1
                                assert newarg-(arg+X//1) == Q(q+k-1,D)-(i%b+k)//b


def scalar_checks():
    # Directed Taylor polynomials suffice for every transcendental comparison.
    assert low_exp(Q(".693147181")) > 2
    assert low_exp(Q(1)) > Q(8,3)
    assert low_exp(Q(".325")) > Q(4,3)
    assert log_hi(Q("1.6")) < Q(".5")
    assert low_exp(Q("-.85")) > Q("0.4")
    assert low_exp(Q("-1.6")) > Q(".2")
    assert low_exp(Q(15,8)) > 5
    # Strict concavity check for 1+log(c)-.9c, at c=.75 and 1.6.
    assert 1-log_hi(Q(4,3)) > Q(".9")*Q(".75")
    assert low_exp(Q("-.44")) > Q(5,8)
    # Fast carry weights.
    assert low_exp(Q("1.6"))*(1-Q(".49")*Q("1.6")) > 1
    assert low_exp(Q("4.125")) > 18
    assert low_exp(Q(".75")) > 2
    b = 2048
    # Smaller c and m give a smaller allowance on the graph.
    assert 1-log_hi(Q(4,3)) > Q(".94")*Q(".75")
    assert 1-log_hi(Q(5,4)) > Q(".94")*Q(".8")
    assert low_exp(Q(".75")*(4-Q("1.19"))) > Q("6.25")
    assert Q(".75")/(1/low_exp(Q("-.8"))-1) > Q(".56")
    assert low_exp(Q(".75")*Q("3.5")) > 12
    assert (7/(Q(".49")*(Q(".49")-Q(1,b))) +
            1/(Q(".49")-Q(1,b))**2) < 36
    assert (7+Q(36,b)/Q(".75"))/(1-(7*Q(".8")+Q(36,b))/b) < Q("7.1")
    assert (12/(Q(".49")*(Q(".49")-Q(1,b))) +
            1/(Q(".49")-Q(1,b))**2) < 60
    assert (12+Q(60,b)/Q(".75"))/(1-(12*Q("1.6")+Q(60,b))/b) < 13
    assert (8/(Q(".49")*(Q(".49")-Q(1,b))) +
            1/(Q(".49")-Q(1,b))**2) < 40
    assert (8+Q(40,b)/Q(".75"))/(1-(8*Q(".8")+Q(40,b))/b) < Q("8.2")
    assert (14/(Q(".49")*(Q(".49")-Q(1,b))) +
            1/(Q(".49")-Q(1,b))**2) < 66
    assert (14+Q(66,b)/Q(".75"))/(1-(14*Q("1.6")+Q(66,b))/b) < 15
    # Four uses of centered averaging, plus the accelerated start.
    for l in range(2,11):
        for gain in (Q(0),Q(".2")):
            pos = Q("7.2")+Q(l,4)+Q("1.01")*(l+1)-gain*(2+Q(l+1,2))
            neg = Q("3.2")+Q(l,4)+Q("1.50")*(l+1)-gain*(1+Q(l+1,2))
            act = Q("2.2")+Q(l,4)+Q("1.0")*(l+1)-gain*(1+Q(l+1,2))
            for H,R,motion,g,fee in (
                    (Q("2.01")-gain,Q("2.01")-gain,Q("1.96"),Q("5.1")-gain,pos),
                    (3-gain,0,2-gain,Q("3.1")-gain,neg),
                    (2-gain,0,1-gain,Q("2.1")-gain,act),
                    (Q("3.01"),Q("3.1"),Q("1.41"),Q("5.6"),Q(28)),
                    (Q(2),Q(2),Q(".2"),Q("3.3"),Q(20))):
                assert 1+motion+R+H*l*l/(4*b) < g
                delay = 3 if fee==20 else Q(R)*b/(b-1)
                assert g+Q(l,4)+delay+H*(l+1)/2 < fee
            assert (pos+1+20)/b < Q(".024")
    assert Q("1.5")+Q(9+2*6, b) < Q("1.52")
    assert (Q("5.1")+Q("2.5")+Q("2.01")*b/(b-1))/b < Q(".005")
    assert Q(".019")-Q(".005")-Q(".01") > 0
    assert (Q(".2")+Q(1,b))*9 < 2
    assert (Q(".1")*b-1-9)/10*Q(b-1,b)-Q(".1")-9*Q(".21") > 5
    assert (Q(".9")-Q(".065")-Q(".01")) > Q(".8")
    assert Q(9,b) < Q(".005")
    assert 9*Q(".07")*b/(b-1) < Q(".65")
    assert (1-Q(1,b))*(b//10-2) > 8
    assert (3*Q("2.9")+Q("5.8"))/b < Q(".01")
    assert Q(".18")+Q(".01") < Q(".2")
    assert Q(".18")+Q(2,b) < Q(".2")
    assert 305*b < b*b//4
    assert 1+4*b < 5*b
    # The narrow range uses RadixBand.
    assert (1+1/low_exp(Q(9)))/low_exp(Q("-.66")) < 1+low_exp(Q("-.06"))
    assert (1+1/low_exp(Q(9)))/low_exp(Q("-.676")) < 1+low_exp(Q(-1,30))
    # Wider ranges use the explicit harmonic formula.
    for B,_ in costbands():
        q,j,s = parameters(B)
        if q:
            assert q >= 160 and 5 <= j <= q//20
            hj = Q(sum(ceil(Q(S,k)) for k in range(1,j+1)),S)
            # log(j) >= .693...*n + log(j / 2^n), using the same positive series.
            n = j.bit_length()-1
            t = Q(j-2**n,j+2**n)
            lower = n*Q(".69314718")+2*sum(t**k/k for k in range(1,22,2))
            assert low_exp(Q("-.69314718")) > Q(1,2)
            v = 1+lower+Q(49,50*q)-Q(j,q)*(Q("5.92")+log_hi(Q(q,j)))
            assert v/(1+hj)-Q(5,2*q) > s
            assert log_hi(Q(q))+4 <= 20


def check_cycle(A):
    F, c = fast(A)
    flow = Flow(A)
    ua, da = rates(A, flow)
    _, p, _, q = first(A)
    extra = launches(flow, p, q)
    rows = []
    for B, C in costbands():
        out = cost_row(A, flow, F, c, ua, da, extra, B, C)
        if out is not None:
            row, ln, sk = out
            assert row[0] > 0, (B, row)
            rows.append((B, row, ln, sk))
    return len(A), rows


def report(outputs):
    results = {B: [] for B, _ in costbands()}
    count = skipped = bins = 0
    loops = [0]*11
    for length, rows in outputs:
        loops[length] += 1
        for B, row, ln, sk in rows:
            results[B].append(row)
            bins += 1
            count += ln
            skipped += sk
    assert loops[2:] == [1, 2, 3, 6, 9, 18, 30, 56, 99]
    assert (bins, count, skipped) == (6752, 507114, 195163)
    print("Rational cycles, radix intervals, pairs, tested cells, excluded cells")
    print(sum(loops), len(results), bins, count, skipped)
    print("B, smallest lower margin scaled by 10^10, cycle, cell, n, k, 10u")
    for B, rows in results.items():
        print(B, *min(rows)[:6])


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 17))
    args = parser.parse_args()
    scalar_checks()
    signed_identities()
    if args.jobs == 1:
        report(map(check_cycle, cycles()))
    else:
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            report(pool.map(check_cycle, cycles()))


if __name__ == "__main__":
    main()
