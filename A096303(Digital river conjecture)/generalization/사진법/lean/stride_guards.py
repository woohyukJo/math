"""Generate displacement bounds for the odd-clock carry proof."""
from pathlib import Path

s = [0]
g = [0]
for i in range(1, 8192):
    s.append(s[i//4] + i%4)
    g.append(max(g[-1], i+s[i]))

def word(a, b):
    m = r = 0
    for j in reversed(range((3*b+1)//2)):
        r = max(0, max(3*b-3,g[max(r-1,0)]-1)-s[2*j])
        if r > 6*a:
            return None
        m = (m << 13) + r
    u = max(0, g[max(r-1,0)] + 1 - 3*a)
    if u > 6*a or (u and g[u-1]+(8 if a<6 else 3) > 3*a):
        return None
    return m, u

out = ['import Quaternary.Stride.Guard','namespace Quaternary.Stride',
       'set_option maxHeartbeats 5000000','set_option maxRecDepth 8192','']
a = 1
app = []
while a < 1024:
    b = a
    while a>=6 and b<1023 and word(a,b+1):
        b += 1
    m,u = word(a,b)
    out += [f'theorem bound{a} (k : Nat) (h : {a}≤k) (r : k≤{b}) : ∃ f, Guard k f :=',
            f'  fromHint {a} {b} 0x{m:x} {u} (by decide +kernel)',
            '    (by decide +kernel) (by decide +kernel) (by decide +kernel)',
            '    (by decide +kernel) (by decide) k h r','']
    app += [f'  by_cases h{a} : k≤{b}',f'  · exact bound{a} k (by omega) h{a}']
    a = b+1

out += ['theorem guards (k : Nat) (hk : 1≤k) : ∃ f, Guard k f := by', *app,
        '  exact largeGuard k (by omega)','','end Quaternary.Stride','']
Path('Quaternary/Stride/Guards.lean').write_text('\n'.join(out),encoding='utf8',newline='\n')
