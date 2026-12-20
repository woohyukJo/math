"""Direct base-4 experiment for Section 9.1, independent of the large-scale proof.

The small exponents below are *not* on the induction tower. The test checks
the physical carry mechanism only. It cannot establish coalescence for all
starts. Use Python 3.10+ with assertions enabled.
"""
if not __debug__:
    raise SystemExit("Run without -O")


def s(x):
    assert x >= 0
    # In radix 4 each low bit contributes one, each high bit two.
    even = 0x5555555555555555
    assert x < 1 << 64
    return (x & even).bit_count()+2*(x & (even << 1)).bit_count()


def check(h):
    A = 4**h
    width = A*A
    c = A-3*h-1

    def exit_offset(start):
        # Read the actual block of each input, without forcing a row count.
        z = start
        steps = 0
        while z < 3*width:
            q, y = divmod(z, width)
            z += c+1+q+s(y)
            steps += 1
        return z-3*width, steps

    (u, i), (v, j) = map(exit_offset, (0,1))
    assert i == j == 3*A
    assert (u % 3, v % 3) == (0,1)
    x,y = sorted([u,v])
    delta = y-x-s(x)
    if 0 < delta <= c+1:
        r,rem = divmod(delta-1,3)
        assert rem == 0 and 0 <= r <= c//3
        # A prefix of 3*r ones and tau threes has digit sum c.
        # Incrementing it changes the sum to 3*r+1.
        tau = c//3-r
        assert 3*r+3*tau == c
        assert x+s(x)+3*r+1 == y
        return h,x,y,delta,r
    return h,x,y,delta,None


if __name__ == "__main__":
    print("h x y y-F(x) j")
    for h in range(4,10):
        print(*check(h))
