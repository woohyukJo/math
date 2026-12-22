"""Finite inequalities and the initial word in BaseFour.tex. Python 3.10+."""
if not __debug__:
    raise SystemExit("Run with assertions enabled")


def length(n):
    return 4**n//2


s = [0]*300001
G = [0]*len(s)
for a in range(1,len(s)):
    s[a] = s[a//4]+a%4
    G[a] = max(G[a-1],a+s[a])


def reverse():
    H = 768
    for c,n,B,U in [(0,5,1052,1121), (1,5,1121,1538),
                    (2,8,4648,6199), (3,9,22796,101478)]:
        for extra in (1,0):
            x = peak = B
            for i in reversed(range(length(n))):
                x = max(H, G[x]+c-extra-s[2*i])
                peak = max(peak,x)
            assert peak<=U and (not extra or x<=B)
            print("reverse",c,n,extra,x,peak)


def forward():
    # All states at most H may enter at every input. When c=1, retain
    # only the slower phase, whose allowed input is 2*i or 2*i+2 mod 3.
    for H,n,cap in [(40,4,69), (96,6,324)]:
        peak = H
        for c in range(-max(s[:H+1]), 1+(H==96)):
            active = set()
            for i in range(length(n)):
                if c == 1:
                    active.update(range((2*i+2*(i%2))%3,H+1,3))
                else:
                    active.update(range(H+1))
                active = {x+s[x]+c-s[2*i] for x in active if x+s[x]+c-s[2*i]>H}
                if active:
                    peak = max(peak,max(active))
            assert not active, (H,c)
        print("forward",H,n,peak)
        assert peak<=cap

    active = set()
    peak = 0
    for i in range(64,128):
        active.update(range(25))
        active = {x+s[x]+1-s[2*i] for x in active if x+s[x]+1>=s[2*i]}
        peak = max(peak,max(active))
    print("short late interval",peak,max(active))
    assert peak<=69 and max(active)<=40


def small_carries():
    count = 0
    for k in range(1,8):
        L = 4**k
        for d in (1,2,3):
            C = d*L
            for u in range(1,min(L,3*k)+1,2):
                for z in range(min(3*k+1,(4-d)*L)):
                    t, w = C-u, C+z
                    if ((w-t)*(-1)**(t//2))%3 != 1:
                        continue
                    t,w = t+2,w+s[w]+2-s[t]
                    if w>=t:
                        continue
                    count += 1
                    while w<t:
                        assert C-L<=w<C+L and C-L<=t<C+L
                        t,w = t+2,w+s[w]+2-s[t]
                    assert t<C+L and 0<=w<4*L
    print("small carries",count)


def carry_groups():
    lo = 8
    count = 0
    while lo<16384:
        hi = min(16383,lo+lo//8)
        R = peak = 0
        for j in reversed(range((3*hi+1)//2)):
            R = max(3*hi-3,G[max(R-1,0)]-1)-s[2*j]
            peak = max(peak,R)
        assert 0<R and peak<=6*lo
        first = G[R-1]-3*lo+1
        second = G[max(first-1,0)]-3*lo+3
        assert second<=0
        lo = hi+1
        count += 1
    print("carry groups",count)


def local_repairs():
    for t,w,t_end,w_end in [(3,2,19,21), (5,0,9,-2), (5,3,19,21),
                           (7,0,9,-2), (7,3,21,-2), (7,6,19,21)]:
        while 0<=w<t and t<21:
            t,w = t+2,w+s[w]+2-s[t]
        assert (t,w)==(t_end,w_end)
    print("local repairs OK")


def cap():
    active = set()
    # Include every possible entry up to 3*n+3 at every odd time
    # while respecting strict lag. Negative outputs are ignored.
    for i in range(length(6)):
        active.update(range(min(22,2*i+1)))
        active = {x+s[x]+1-s[2*i] for x in active if 0<=x<2*i+1}
    print("lag cap",max(active))
    assert max(active)<=16


def seed():
    K = 749
    start,stop = 16384,10354
    states = {y for y in range(-374,1122) if (1-2*start+y)%3==2}
    assert len(states)==498
    count = 0
    for t in reversed(range(stop+1,start+1)):
        count += len(states)
        states = {y+(s[y] if y>=0 else K-s[-1-y])-s[2*t-2] for y in states}
    assert states=={735}
    print("signed seed",count,states)


def example():
    # Illustration only. These parameters do not belong to the tower.
    for x in range(1,18):
        if x%3==0:
            continue
        y = x
        for _ in range(512+(x%3==1)):
            y += s[y]+498
        assert y == 262151
    print("illustrative local example OK")


if __name__=="__main__":
    for check in (reverse,forward,small_carries,carry_groups,local_repairs,cap,seed,example):
        check()
    print("All checks passed.")
