"""Integer identities and checks for StripWord. Use --audit for the C tests."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from math import gcd
import os
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_frequency_grid import build


def signed(b, x):
    return x-(b-1)*(x//b+x//(b*b))


def identities():
    rng=Random(14159)
    for b in (2048,2170,65536,70052,104871,131072):
        D=b-1
        B=b*b
        assert 305*b<B//4
        assert 8*b<10*b
        assert 4*b**3 < 2**63
        assert 6*b+12*(6*4096+1) < 10**8
        for _ in range(1200):
            d=rng.randrange(1,D)
            e,y=divmod(2*d,D)
            q=rng.randrange(b)
            u=rng.randrange(b)
            delta=rng.randrange(b//6+1)
            j=rng.randrange(-1,b//2+2)
            x=j*B+rng.randrange(-B,2*B)
            x-=(x-q*b-u-delta-d)%D
            Q=q+u+delta-j
            w=(b*Q+d+j*B-x)//D
            assert j*B+b*Q+d-D*w==x
            nxt=2*x-D*(x//b+j)+1-delta-q-u
            z=w+1-e+(w+d)//b
            assert nxt==x+b+y-d-D*(z-w)
            assert nxt-(x+signed(b,x)+1-delta-q-u)==D*(x//B-j)
            for shift in (0,1):
                p=Q-shift*b
                r=p+(p+d)//D+shift
                h=j*B+b*Q+d-D*r
                if shift:
                    assert h<(j+1)*B<=h+D
                else:
                    assert h-D<j*B<=h
            k=rng.randrange(11,b//8+1)
            c=rng.randrange(b//6+1)
            i=rng.randrange(k*b)
            line=b*i-k*B+c+d-D
            after=b*(i+1)-k*B+c+y-D
            a=(c+d-D)//b
            gap=line+signed(b,line)+D+1-(c-k)-i//b-i%b-after
            assert -b**3<line<0
            assert gap==D*(e-1-a-(i%b+a)//b)>=0
    print("Signed line, strip coordinates and restart identities passed.",flush=True)


def samples(b,l,k):
    # A longest circular interval in the union of shifts. This version
    # uses a difference array instead of tracking the furthest endpoint.
    if k+1>=l:
        return 1
    count=[0]*(l+1)
    for j in range(k+1):
        x=b*j%l
        y=x+k-j+1
        count[x]+=1
        if y>l:
            count[0]+=1
        count[y%l if y>l else y]-=1
    best=run=v=0
    for i in range(2*l):
        if i==l:
            v=0
        v+=count[i%l]
        run=run+1 if v else 0
        best=max(best,run)
    return 1+(l-1)//min(best,l)


def encode(rows):
    return "".join(" ".join(map(str,r))+"\n" for r in rows).encode("ascii")


def check_result(cert, row):
    b,m,a,l,p,q,ku,kl,lag,lv=cert
    assert 2048<=b<=131072 and 3<=m<b and m%2 and (b-1)%m==0
    assert 1<=a<m and gcd(m,a)==1 and pow(2,l,m)==1
    assert 0<=ku<=b//16 and 0<=kl<=b//16 and 10<=lag<=b//8
    assert ku+1<=p<=b//6 and -(b//6)<=q<=p
    assert 0<=q+lag+1 and q+lag+1+kl<=b//6 and lag+1+kl<=b//8
    assert 0<=lv<=12
    assert row[:3]==(b,m,a) and row[5:7]==(0,0), (cert,row)
    assert row[3]==samples(b,l,ku) and row[4]==samples(b,l,kl)


def replay(exe,certs,jobs=1,chunk=1):
    def solve(block):
        output=subprocess.check_output([exe],input=encode(block)).splitlines()
        numbers=[0,0,0]
        for cert,line in zip(block,output,strict=True):
            row=tuple(map(int,line.split()))
            assert len(row)==8
            check_result(cert,row)
            for i,j in enumerate((3,4,7)):
                numbers[i]+=row[j]
        return numbers,len(block)

    n=0
    totals=[0,0,0]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks=[pool.submit(solve,certs[i:i+chunk]) for i in range(0,len(certs),chunk)]
        for future in as_completed(tasks):
            count,m=future.result()
            totals=[a+b for a,b in zip(totals,count)]
            n+=m
            if n==len(certs) or n%100==0:
                print("Word certificates",n,"of",len(certs),totals,flush=True)
    assert n==len(certs)
    return totals


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit",action="store_true")
    parser.add_argument("--file",type=Path)
    parser.add_argument("--jobs",type=int,default=min(14,os.cpu_count() or 1))
    args=parser.parse_args()
    if args.jobs<1:
        parser.error("Choose at least one worker.")
    identities()
    if args.audit or args.file:
        with TemporaryDirectory() as tmp:
            exe=Path(tmp)/("words.exe" if os.name=="nt" else "words")
            build(exe,"../rivers/strip_word.c")
            check=subprocess.check_output([exe,"audit"]).decode("ascii").strip()
            assert check=="segment checks 32000"
            print(check,flush=True)
            if args.file:
                rows=[tuple(map(int,l.split())) for l in args.file.read_bytes().splitlines() if l.strip()]
                assert rows and all(len(r)==10 for r in rows)
                replay(exe,rows,args.jobs)


if __name__=="__main__":
    main()
