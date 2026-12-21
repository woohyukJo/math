"""Independent exact checks of the three routes in Grid/Words.lean.

A zero in the third column specifies a translation to the preceding
coefficient. All other triples specify a mass comparison and waiting time.
"""
from fractions import Fraction
from itertools import accumulate

THREE = [
    (1000, 2000, 1237), (2000, 10000, 3431), (10000, 100000, 20179),
]

FOUR = [
    (20, 30, 22), (27, 100, 0), (100, 200, 161),
    (180, 1000, 0), (400, 1220, 1212), (408, 1300, 0),
    (700, 1700, 1626), (730, 2000, 0), (1000, 3000, 2122),
    (1100, 4000, 3143), (1200, 5000, 4143), (1300, 6000, 5143),
    (1400, 7000, 6143), (1500, 8000, 7143), (1600, 9000, 8143),
    (1700, 10000, 9143), (2001, 10120, 10116), (2009, 10200, 0),
    (2015, 10210, 10207), (2020, 10220, 10213), (2028, 10300, 0),
    (2063, 10340, 10336), (2070, 10350, 10344), (2090, 10380, 10372),
    (2092, 10400, 0), (2100, 11000, 10402), (2190, 11100, 11093),
    (2220, 11130, 11123), (2240, 11160, 11152), (2244, 11200, 0),
    (2300, 11300, 11230), (2500, 11600, 11526), (2540, 12000, 0),
    (3000, 13000, 12237), (3700, 20000, 0), (4010, 20120, 20113),
    (4030, 20150, 20142), (4035, 20200, 0), (4100, 20300, 20239),
    (4120, 20330, 20322), (4127, 20400, 0), (4200, 20500, 20461),
    (4250, 21000, 0), (5000, 22000, 21433), (5900, 23000, 22932),
    (6200, 23300, 23235), (6400, 23600, 23526), (6440, 24000, 0),
    (7000, 25000, 24300), (9000, 28000, 27267), (9200, 30000, 0),
    (10000, 100000, 30219),
]

FIVE = [
    (100, 20, 13), (108, 100, 0), (200, 200, 175),
    (290, 300, 293), (320, 330, 323), (327, 400, 0),
    (400, 500, 450), (450, 1000, 0), (602, 1080, 1074),
    (604, 1100, 0), (1000, 2000, 1303), (1800, 10000, 0),
    (2000, 10100, 10050), (2090, 10200, 10193), (2120, 10230, 10223),
    (2127, 10300, 0), (2200, 10400, 10350), (2260, 11000, 0),
    (3000, 12000, 11423), (5100, 14200, 14130), (5180, 15000, 0),
    (6000, 16000, 15685), (6400, 20000, 0), (6404, 20001, 20001),
]


def digits(n):
    return sum(map(int, str(n)))


def check():
    r = Fraction(7, 8)
    scale = sum(r**j for j in range(10))
    mass = list(accumulate((r**digits(i) for i in range(100000)), initial=0))
    for c, route in enumerate((THREE, FOUR, FIVE), 3):
        x = 61 if c == 5 else 0
        t = shifts = 0
        factor = Fraction(2108 * 998, 10004) * r**(c - 5) / scale**3
        for y, u, z in route:
            assert x < y <= 10000 and t < u <= 100000
            if z:
                assert t <= z < 100000
                cost = mass[z] - mass[t] + scale**(-12)
                assert cost < factor * (mass[y] - mass[x])
                if u > z:
                    assert digits(z) + 2 >= digits(y) + c
                    assert all(digits(j) + 1 >= digits(y) + c for j in range(z+1, u))
            else:
                assert c > 3 and u == 10 * (t//10 + y - x)
                assert all(digits(t//10 + j) == digits(x + j) + 1 for j in range(y-x))
                shifts += 1
            x, t = y, u
        assert (x, t) == ((6404, 20001) if c == 5 else (10000, 100000))
        print("coefficient", c, "steps", len(route), "translations", shifts, "end", x, t)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check()
