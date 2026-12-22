"""Finite inputs to the unrestricted base-seven reduction. No external data."""
if not __debug__:
    raise SystemExit("Run without -O")

b,D = 7,6
B = b**3
P = b**7
s = bytearray(300000)
G = [0]*len(s)
for i in range(1,len(s)):
    s[i]=s[i//b]+i%b
    G[i]=max(G[i-1],i+s[i])


def forward():
    peak=0
    H=168
    for c in range(max(s[:H+1])+1):
        states=set()
        floor=set(range(H+1))
        for i in range(b**4):
            states={x+s[x]-s[i]-c for x in states|floor if x+s[x]-s[i]-c>H}
            if states:
                peak=max(peak,max(states))
        assert not states
    assert peak<=401
    print("forward",peak)


def lag():
    for entry,start,strict in [(168,0,True),(42,60,False)]:
        peak=0
        states=set()
        for i in range(start,b**4):
            states.update(range(entry+1))
            states={x+s[x]+1-s[i] for x in states if x>=0 and (not strict or x<i)}
            peak=max(peak,max(states,default=0))
        assert peak<=401 and max(states)<=168
        print("diagonal",start,entry,peak,max(states))


def reverse():
    # floor, coefficient, depth, incoming height, peak
    for H,c,k,V,U in [(49,1,3,236,859),(49,2,4,859,2808),
                      (98,1,4,530,1629)]:
        for extra in (1,0):
            x=pk=V
            for i in reversed(range(b**k)):
                x=max(H,G[x]+c-extra-s[i])
                pk=max(pk,x)
            print("reverse",H,c,k,extra,x,pk)
            assert pk<=U and (not extra or x<=V)


def terminal():
    def base(x):
        return x+46-s[-1-x] if x<0 else x+5+s[x]
    # j >= 7. The difference v-i modulo 6 alternates between
    # 0 and 0, 2 and 4, or 4 and 2 after a single step.
    for phase in (0,2,4):
        low=-402
        for u in reversed(range(4*B)):
            x=low+(u-phase*(-1)**u-low)%D
            best=base(x)
            z=x+D
            while z<max(0,best):
                best=min(best,base(z))
                z+=D
            low=best-s[u]
            assert -402<=low<100000
        print("terminal",phase,low)
        assert low>=43*60


def carry():
    count=0
    for k in range(1,5):
        L=b**k
        for digit in range(1,b):
            C=digit*L
            for u in range(1,min(D*k,L)+1):
                for z in range(min(D*k+1,(b-digit)*L)):
                    i,w=C-u,C+z
                    i,w=i+1,w+s[w]+1-s[i]
                    if w>=i:
                        continue
                    count+=1
                    while w<i:
                        assert C-L<=w<C+L and i<C+L
                        i,w=i+1,w+s[w]+1-s[i]
                    assert i<C+L and w<b*L
    print("small carry losses",count)
    a=5
    groups=0
    while a<1024:
        h=min(1023,a+a//8)
        R=peak=0
        for j in reversed(range(D*h)):
            R=max(D*h-2,G[max(0,R-1)])-s[j]
            peak=max(peak,R)
        assert peak<=6*D*a and peak<b**a
        for j in range(5):
            if R<=0:
                break
            R=G[R-1]+1-D*a+s[j]
            assert R<=peak
        assert R<=0
        groups+=1
        a=h+1
    print("large carry groups",groups)


def early():
    count=0
    for i in range(1,6):
        for y in range(i):
            j=i
            while 0<=y<j and j<10:
                j,y=j+1,y+s[y]+1-s[j]
            assert j<=9 and (y>=j or -5<=y<0)
            count+=1
    print("local repairs",count)


def seed():
    # Run the first signed word from a larger interval than needed.
    values=set(range(-2*B,1630))
    for t in range(2401,1938,-1):
        values={y+(s[y] if y>=0 else 35-s[-1-y])-s[t-1] for y in values}
    print("seed",sorted(values))
    assert values=={-8,6,8}


if __name__=="__main__":
    for fn in (forward,lag,reverse,terminal,carry,early,seed):
        fn()
    print("All finite inputs confirmed.")
