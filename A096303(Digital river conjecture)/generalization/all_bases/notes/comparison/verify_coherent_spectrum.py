"""Finite spectrum and rational motion checks for the coherent multipliers."""
import argparse
from array import array
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import isqrt, prod
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_crossing_potential import log_bounds
from verify_frequency_grid import PI, PRIMES, SQ, squared, build, up
from verify_jump_spectrum import classes, SMALL, space_cost
from verify_coset_energy import UP

N, CUT, K, D, RATE, M = 832, 4096, 88, 1024, 256, 3500
B, S = 2**24, 10**6
STRETCH = 1+Q(1,RATE)+Q(1,D)
NODES = (Q(0),Q(1),Q(2),Q(13,4),Q(19,4))
MODES = ((0,155),(0,183),(1,208))
HALF = Q(1,2)
# P lower and upper endpoints, charge ceilings in hundredths.
ROWS = (
    (2, 3, 4140),
    (3, 4, 4200),
    (4, 5, 4200),
    (5, 6, 4290),
    (6, 8, 4200),
    (8, 12, 4250),
    (12, 16, 4200),
    (16, 20, 4230),
    (20, 24, 4100),
    (24, 32, 4140),
    (32, 40, 4110),
    (40, 48, 4070),
)
assert PRIMES[:5] == (3,5,7,11,13) and len(PRIMES) >= 11


def upper(x, den=S):
    return Q(-(-x*den//1),den)


def root_up(x):
    return Q(isqrt(x*SQ*SQ)+1,SQ)


@cache
def factors(n):
    p, result = 2, []
    while p*p <= n:
        if n%p == 0:
            a = 0
            while n%p == 0:
                n //= p
                a += 1
            result.append((p,a))
        p += 1
    if n > 1:
        result.append((n,1))
    return tuple(result)


@cache
def replacements(n):
    # A representative h can stand for all g in out[h].
    out = {}
    for g in range(1,n+1,2):
        small = prod(p**a for p,a in factors(g) if p in SMALL)
        large = [(p,a) for p,a in factors(g) if p not in SMALL]
        for ps in combinations(PRIMES[5:11],len(large)):
            if all(p >= q for (p,a),q in zip(large,ps)):
                h = small*prod(q**a for (p,a),q in zip(large,ps))
                assert h <= g
                out.setdefault(h,[]).append(g)
    return out


@cache
def weights():
    return [0]+[squared(k,K,80) for k in range(1,CUT+1)]


def tails():
    residual = [Q(0)]+[Q(up(weights()[k]*100000,314159*k),SQ)
                        if k>N else Q(0) for k in range(1,CUT+1)]
    mass = sum(residual)+Q(K*K,2*CUT*CUT)/PI
    moment = sum(x*root_up(k) for k,x in enumerate(residual))
    moment += Q(2*K*K,3*CUT*isqrt(CUT))/PI
    maps = replacements(CUT)

    @cache
    def term(d):
        u = root_up(d)*prod(1-1/root_up(p) for p,_ in factors(d))
        z = sum(residual[d::d])+Q(2*K*K,d**3*(2*(CUT//d)+1)**2)/PI
        return upper(u*z,SQ)

    @cache
    def ceiling(h):
        return max(map(term,maps[h]))

    pairs = []
    for ps,(low,terms) in classes().items():
        w = sum(ceiling(h) for h,_,_ in terms)
        w += Q(5*K*K,4*CUT**2)/PI*prod(1+Q(SQ,isqrt(p*SQ*SQ)) for p in ps)
        pairs.append((low,w))
    assert mass < Q(".00092") and moment < Q(".03724")
    assert Q("6.01")+2*log_bounds(Q(8192))[1]<25
    assert (25*mass+Q(19,8)*moment)/PI < Q(".036")
    assert Q(4096,3500)/PI < Q(".373")
    assert Q("4.6")*Q(".373")**2*5793/(4096**2)<Q(".001")
    assert Q("43")/4096+Q(250,B) < Q(".012")
    for cap,r in TAIL:
        assert cap*max(w for low,w in pairs if low<=cap) < Q(r,10000)
    print("The two moments and all tails passed.")


TAIL = ((3,65),(4,98),(6,163),(8,244),(12,400),(16,600),
        (24,980),(32,1430),(40,2000),(48,2400))


def tail_at(p):
    w = next(Q(r,10000) for cap,r in TAIL if p<=cap)
    return Q(".078")+w, upper((Q(".398")+3*w)/(8*PI)), Q(".036")


def masks(g):
    return next(h for d,h in ((1,32),(3,16),(7,8),(17,4),(45,2),(N,1)) if g<=d)


def spectrum(exe, jobs, mode):
    im,c = mode
    count, r = 0, D
    while r < 48*D:
        r = up(r*(RATE+1),RATE)
        count += 1
    assert count == 963
    gs = range(1,N+1,2)
    w = [0]+[up(weights()[k]*100000,314159*k*256) for k in range(1,N+1)]
    raw = {g:" ".join(map(str,w[g::g])).encode("ascii") for g in gs}
    table = {g:array("I",[0])*(masks(g)*48*76*8) for g in gs}
    tasks = []
    for g in gs:
        parts = 10 if g==1 else 3 if g==3 else 1
        for i in range(parts):
            tasks.append((g,count*i//parts,count*(i+1)//parts))

    def scan(t):
        g,l,r = t
        args = [exe,*map(str,(D,RATE,N,im,c,M,g,masks(g),l,r))]
        out = subprocess.check_output(args,input=raw[g])
        return g,out

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {pool.submit(scan,t) for t in tasks}
        for n,f in enumerate(as_completed(list(pending)),1):
            pending.remove(f)
            g,out = f.result()
            v = table[g]
            for line in out.splitlines():
                if not line:
                    continue
                mask,b,h,*z = map(int,line.split())
                assert 0<=mask<masks(g) and 1<=b<48 and 0<=h<76 and len(z)==8
                i = ((48*mask+b)*76+h)*8
                for q,y in enumerate(z):
                    if y>v[i+q]:
                        v[i+q] = y
            if n%100==0 or n<=30 and n%10==0:
                print(mode, n, "of", len(tasks), flush=True)
    for g,v in table.items():
        for mask in range(masks(g)):
            base = 48*mask*76*8
            assert all(v[i] for i in range(base+76*8+5,base+48*76*8,8))
    return table

def outer(table, lower, upper_p):
    maps = replacements(N)
    last = min(47, int(upper_p*STRETCH))

    @cache
    def item(g, mask, power):
        pieces = []
        for j in maps[g]:
            first = max(int(lower/j), 2**power)
            if first > last:
                continue
            start = 48*(mask & (masks(j)-1))
            v = table[j]
            pieces.extend(v[(start+r)*608:(start+r+1)*608]
                          for r in range(first,last+1))
        if not pieces:
            return (0,)*608
        return tuple(map(max,zip(*pieces,strict=True)))

    groups = []
    for low, terms in classes().values():
        if low > upper_p:
            continue
        parts = [item(h,m,r) for h,m,r in terms if h<=N]
        groups.append(tuple(map(sum,zip(*parts,strict=True))))
    top = list(map(max,zip(*groups,strict=True)))
    return [top[8*i:8*i+8] for i in range(76)]


def mean_bounds(top):
    top = Q(top)
    h = int(4096/(top-1))
    mu = (top-1)/4096
    d = 2*top/B+(Q(1,h)+mu*(log_bounds(Q(h))[1]+Q(".81")+Q(1,30*h*h)))/PI
    return upper(d), upper(UP*K*(mu+2*top/B)), upper(Q(13577,1000)*top/4096)


@cache
def reciprocal(m,v,e,d,eps):
    if m<=0:
        return Q(2)
    z1,z2 = log_bounds(1+1/m)
    H = upper(z2,10**10)
    z = -upper(-m*z1,10**10)
    assert 0 < z < 1
    w = upper(log_bounds(1/z)[1]-1+z)
    k2 = (H-1/v)/v
    if k2<=0:
        return Q(2)
    k = Q(isqrt(k2.numerator*10**8//k2.denominator)+1,10000)
    rate = eps*(k*v+(H-1/v)/k)/2
    fixed = 2*d/v+eps*(k*(1+e)+(w+e/v**2)/k)/2
    return upper((1+fixed)/(1-rate)) if rate<1 else Q(2)


def motions(a,b,d,ds,eps):
    # Disjoint branches may be tested on a common closed cost cell.
    q0 = upper(1/(1-ds)) if ds<HALF else Q(2)
    if a <= -HALF-d:
        r = min(-HALF-d,b)
        m = Q("1.5")-a+d
        y = (1-a+d)/(1+HALF/m)
        z = Q(1,8)*(1+1/m)/(1+HALF/m)
        t = Q("1.5")+r+d
        v = y-1+max(t,Q(0))**2
        e = z+(Q(1,4) if t>0 else 0)
        q = min(q0,space_cost(int(-100*r)),reciprocal(-t,v,e,d,eps))
        if t<0:
            h = 2*d/((-t)*(1-t))
            if h*(1-a+d)<1:
                q = min(q,upper((1+2*d/(-t)+Q("1.125")*h)/(1-h*(1-a+d))))
        yield (a,r,v,e,y,z,q,0)
    if b>=-HALF-d and a<=HALF+d:
        l = max(a,-HALF-d)
        r = min(b,HALF+d)
        t = HALF+d-l
        v = 1+(t*t if t<=1 else 2*t-1)
        m = Q("1.5")-l+d
        y = (1-l+d)/(1+HALF/m)
        z = Q(1,8)*(1+1/m)/(1+HALF/m)
        yield (l,r,v,Q(".25"),y,z,q0,1)
    if b>=HALF-d:
        l = max(a,HALF-d)
        m = b+HALF+d
        y = (b+d)/(1+HALF/m)
        z = Q(1,8)*(1+1/m)/(1+HALF/m)
        t = l-HALF-d
        q = min(q0,reciprocal(t,1+y,z,d,eps))
        if t>1:
            h = 2*d/(t*(1+t))
            if h*(1+b+d)<1:
                q = min(q,upper((1+2*d/t+Q("2.125")*h)/(1-h*(1+b+d))))
        yield (l,b,1+y,z,y,z,q,2 if t<=1 else 3)


def phi(tau,beta,w):
    x = beta*w
    if not tau:
        return Q(0)
    return x if 2*x<=tau else tau-Q(tau*tau,4)/x



def ceil_cost(x):
    return -(-S*x//1)


def mul(i,j):
    return up(i*j,S)


SLATES = [(0,0,Q(k,2)) for k in range(15)]
SLATES += [(t,b,Q(k,2)) for t in (6,8,10)
           for b in (20,40,80) for k in (0,2,4)]
SLOPES = [(Q(i,16), Q(i+1,16)*STRETCH) for i in range(76)]


@cache
def penalties(end):
    return [int(S*(k*end+phi(t,b,end))) for t,b,k in SLATES]


def interpolate(row, end):
    i = next((i for i in range(4) if end<=NODES[i+1]),3)
    t = (end-NODES[i])/(NODES[i+1]-NODES[i])
    assert 0<=t<=1
    return up((1-t).numerator*row[i]+t.numerator*row[i+1],t.denominator)


def prepare(table,top):
    rt,dt,jt = tail_at(top)
    bands = []
    for i,(lo,hi) in enumerate(SLOPES):
        if hi>NODES[-1]:
            break
        row = table[i]
        xy = (lo,hi)
        maxes = []
        for end in xy:
            p = interpolate(row,end)+ceil_cost(rt+dt*end)
            maxes.append(p)
        den = row[5]+ceil_cost(dt)
        jump = row[6]+ceil_cost(dt)
        fixed = row[7]+ceil_cost(jt)
        budgets = [max(maxes[0]-u,maxes[1]-v)
                   for u,v in zip(penalties(lo),penalties(hi),strict=True)]
        bands.append((den,jump,fixed,budgets))
    return bands


def estimate(tables,mode,motion,d,eps):
    a,b,v,e,y,z,q,style = motion
    lo,hi = a-HALF-d,b+Q("1.5")+d
    mixed = lo<=0<=hi
    real = mode[0]==0
    if (mixed or style in (1,2)) and not real:
        return (100*S,None)
    l = 0 if mixed else min(abs(lo),abs(hi))
    h = max(-lo,hi)
    table = tables[mode]
    i0,i1 = int(16*l/STRETCH),int(16*h)
    assert i1<len(table)
    bands = table[i0:i1+1]
    den = max(t[0] for t in bands)
    fixed = max(t[2] for t in bands)+ceil_cost(Q(".001"))
    jump = den
    if style in (0,3):
        j0 = 0 if mixed else int(16*(l+HALF)/STRETCH)
        j1 = int(16*(h-HALF))
        assert 0<=j0<=j1<len(table)
        jump = min(den,max(t[1] for t in table[j0:j1+1]))
    if style==2:
        assert a>=Q(".93")
        wait = mul(den,ceil_cost(max(0,Q("1.5")+d-a)))
    else:
        wait = 0
    rate0 = ceil_cost(Q(12,4096))
    extra = mul(den,ceil_cost(eps))
    edge = mul(den,ceil_cost(eps/4))
    sq = ceil_cost(eps**2)
    v,e,y,z,q = map(ceil_cost,(v,e,y,z,q))
    upper = 100*S
    who = None
    limit = len(SLATES) if mixed else 15
    rs = map(max,zip(*(row[3][:limit] for row in bands),strict=True))
    for n,r in enumerate(rs):
        tau,beta,k = SLATES[n]
        u = int(k*S)+extra+beta*sq
        g = edge+beta*sq
        rate = max(0,r)+rate0+mul(u,v)
        end = fixed+mul(u,e)+g*(2 if mixed else 1)
        seam = jump+(2*g if mixed else 0)
        if style==1:
            rate += mul(max(0,jump-u),y)
            end += 2*jump+mul(max(0,jump-u),z)+max(0,u-jump)
        else:
            rate += mul(jump,y)
            end += mul(jump,z)+jump+wait
            seam += wait
        piece = 2*rate+seam+tau*S
        if not tau:
            piece = min(piece,mul(q,rate+seam)+seam)
        value = piece+end
        if value<upper:
            upper,who = value,(mode,tau,beta,int(k*2),style)
    return upper+ceil_cost(Q(".373")*(h+Q(1,3))),who


def check_interval(params,tab,report=False):
    a,b,cap = params
    p,top = Q(a),Q(b)
    d,ds,eps = mean_bounds(top)
    tables = {mode:prepare(t,top) for mode,t in tab.items()}
    tests = []
    for i in range(-307,307):
        l,r = Q(i,100),Q(i+1,100)
        if l>Q(".082")+d and r<Q(".937"):
            continue
        for motion in motions(l,r,d,ds,eps):
            z,who = min(estimate(tables,m,motion,d,eps) for m in tables)
            tests.append((z,i,who))
    worst = max(tests)
    if report:
        print("P",a,b,"charge in millionths",worst[0],"cell",worst[1],flush=True)
    return worst[0]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true", help="compute the three spectra")
    parser.add_argument("--jobs", type=int, default=min(12,os.cpu_count() or 1))
    parser.add_argument("--masks", action="store_true", help="check C exclusion masks")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    if args.jobs<1:
        parser.error("Choose a positive number of workers.")
    tails()
    if not (args.grid or args.masks):
        return
    result = {row:{} for row in ROWS}
    with TemporaryDirectory() as folder:
        exe = Path(folder)/("coherent.exe" if os.name=="nt" else "coherent")
        build(exe, "coherent_spectrum.c")
        assert subprocess.check_output([exe]).strip() == b"1365 masks passed"
        print("All exclusion masks passed.",flush=True)
        if not args.grid:
            return
        for mode in MODES:
            t = spectrum(exe,args.jobs,mode)
            for row in ROWS:
                a,b,_ = row
                result[row][mode] = outer(t,Q(a),Q(b))
            del t
    for row,t in result.items():
        assert check_interval(row,t,True) <= row[2]*10000
    print("All cost intervals passed.")


if __name__=="__main__":
    main()
