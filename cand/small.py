s=lambda x: bin(x).count('1')
F=lambda x: x+s(x)
# predecessors of value 60 at clock 64 under v_{i+1}=F(v_i)+1-s(i), values in [0,128)
cur={60}
for clk in range(63,55,-1):
    prev={w for w in range(128) if F(w)+1-s(clk) in cur}
    print(clk, sorted(prev)); cur=prev
# early check: start at clock i0 in 1..6 with 0<=v<i0
worst=0; ok=True
for i0 in range(1,7):
    for v0 in range(i0):
        v,i=v0,i0; res=None
        while i<=109:
            if v>=i and i<56: res=('diag',i); break
            if -6<=v<0: res=('neg',i,v); break
            if v<-6: res=('BAD-low',i,v); break
            v=F(v)+1-s(i); i+=1
        if res is None or res[0]=='BAD-low': ok=False; print('FAIL',i0,v0,res)
        worst=max(worst,res[1])
print('early ok' if ok else 'early FAIL', 'latest stop clock', worst)
